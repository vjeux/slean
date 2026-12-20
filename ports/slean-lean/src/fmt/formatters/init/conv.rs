//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Conv.lean` (Copyright Lean FRO,
//! Apache 2.0): the formatters of the `conv` tactic language.

use crate::fmt::common_formatters::{
    fmt_alts_tactic, fmt_named_argument_term, fmt_rw_like, fmt_seq, fmt_simp_like,
};
use crate::fmt::formatters::init::tactics::{
    fmt_case_declaration, fmt_extract_lets_like, fmt_lift_lets_like, fmt_next_like,
};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_CONV_SEQ1_INDENTED = "Lean.Parser.Tactic.Conv.convSeq1Indented";
    K_CONV_SEQ_BRACKETED = "Lean.Parser.Tactic.Conv.convSeqBracketed";
    K_CONV_SEQ = "Lean.Parser.Tactic.Conv.convSeq";
    K_OCCS_INDEXED = "Lean.Parser.Tactic.Conv.occsIndexed";
    K_OCCS = "Lean.Parser.Tactic.Conv.occs";
    K_ARG_ARG = "Lean.Parser.Tactic.Conv.argArg";
    K_ARG = "Lean.Parser.Tactic.Conv.arg";
    K_EXT = "Lean.Parser.Tactic.Conv.ext";
    K_CHANGE = "Lean.Parser.Tactic.Conv.change";
    K_DELTA = "Lean.Parser.Tactic.Conv.delta";
    K_UNFOLD = "Lean.Parser.Tactic.Conv.unfold";
    K_CLEAR = "Lean.Parser.Tactic.Conv.clear";
    K_INTRO = "Lean.Parser.Tactic.Conv.convIntro___";
    K_APPLY = "Lean.Parser.Tactic.Conv.convApply_";
    K_NESTED_TACTIC_CORE = "Lean.Parser.Tactic.Conv.nestedTacticCore";
    K_NESTED_TACTIC = "Lean.Parser.Tactic.Conv.nestedTactic";
    K_CONV_TACTIC = "Lean.Parser.Tactic.Conv.convTactic";
    K_CONV_CONV_SEQ = "Lean.Parser.Tactic.Conv.convConvSeq";
    K_NESTED_CONV = "Lean.Parser.Tactic.Conv.nestedConv";
    K_PAREN = "Lean.Parser.Tactic.Conv.paren";
    K_ALL_GOALS = "Lean.Parser.Tactic.Conv.allGoals";
    K_ANY_GOALS = "Lean.Parser.Tactic.Conv.anyGoals";
    K_FOCUS = "Lean.Parser.Tactic.Conv.focus";
    K_FAIL_IF_SUCCESS = "Lean.Parser.Tactic.Conv.failIfSuccess";
    K_TRY = "Lean.Parser.Tactic.Conv.convTry_";
    K_REPEAT = "Lean.Parser.Tactic.Conv.convRepeat_";
    K_CASE = "Lean.Parser.Tactic.Conv.case";
    K_CASE_PRIME = "Lean.Parser.Tactic.Conv.case'";
    K_NEXT = "Lean.Parser.Tactic.Conv.convNext__=>_";
    K_DOT = "Lean.Parser.Tactic.Conv.conv·_";
    K_RW = "Lean.Parser.Tactic.Conv.convRw__";
    K_ERW = "Lean.Parser.Tactic.Conv.convErw__";
    K_REWRITE = "Lean.Parser.Tactic.Conv.rewrite";
    K_SIMP = "Lean.Parser.Tactic.Conv.simp";
    K_DSIMP = "Lean.Parser.Tactic.Conv.dsimp";
    K_SIMP_TRACE = "Lean.Parser.Tactic.Conv.simpTrace";
    K_DSIMP_TRACE = "Lean.Parser.Tactic.Conv.dsimpTrace";
    K_PATTERN = "Lean.Parser.Tactic.Conv.pattern";
    K_EXTRACT_LETS = "Lean.Parser.Tactic.Conv.extractLets";
    K_LIFT_LETS = "Lean.Parser.Tactic.Conv.liftLets";
    K_ENTER_PATTERN = "Lean.Parser.Tactic.Conv.enterPattern";
    K_ENTER_ARG = "Lean.Parser.Tactic.Conv.enterArg";
    K_ENTER = "Lean.Parser.Tactic.Conv.enter";
    K_FIRST = "Lean.Parser.Tactic.Conv.first";
    K_CONV = "Lean.Parser.Tactic.Conv.conv";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq";
    K_DISCHARGER = "Lean.Parser.Tactic.discharger";
    K_BINDER_IDENT = "Lean.binderIdent";
    K_IDENT = "ident";
    K_NUM = "num";
    K_GROUP = "group";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `tk args*`: a keyword applied to the formatted array at argument 1.
fn keyword_applied_to_array(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let args = fmt_array(m, &args(&arg(stx, 1)))?;
    let mut terms = vec![tk];
    terms.extend(args);
    Ok(pseudo_app(&terms))
}

/// `tk t`: a keyword applied to the syntax at argument 1.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, t]))
}

/// `tk =>%$arrowTk s`: an assignment of the syntax at argument 2.
fn assignment(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let arrow_tk = fmt(m, arg(stx, 1))?;
    let s = fmt(m, arg(stx, 2))?;
    Ok(l::assignment_declaration(tk, arrow_tk, s, false))
}

/// `tk s`, `s` a `convSeq`: a keyword-prefixed sequence.
fn keyword_prefixed_seq(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let s = fmt(m, arg(stx, 1))?;
    Ok(l::keyword_prefixed_seq(
        tk,
        s,
        l::KeywordPrefixedSeqFormat::NonSticky,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convSeq1Indented",
    decl = "Lean.Fmt.fmtConvSeq1Indented",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:21"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvSeq1Indented", boxed)]
pub fn fmt_conv_seq1_indented(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONV_SEQ1_INDENTED.get()))?;
        fmt_seq(m, ";", &args(&arg(&stx, 0)), None)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convSeqBracketed",
    decl = "Lean.Fmt.fmtConvSeqBracketed",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvSeqBracketed", boxed)]
pub fn fmt_conv_seq_bracketed(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONV_SEQ_BRACKETED.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let convs = fmt_seq(m, ";", &args(&arg(&stx, 1)), None)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::bracketed(
            lb_tk,
            convs,
            rb_tk,
            l::BracketFormat::sparse(p::hard_nl()),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convSeq",
    decl = "Lean.Fmt.fmtConvSeq",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:38"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvSeq", boxed)]
pub fn fmt_conv_seq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONV_SEQ.get()))?;
        let s = arg(&stx, 0);
        check(
            is_of_kind(&s, K_CONV_SEQ_BRACKETED.get())
                || is_of_kind(&s, K_CONV_SEQ1_INDENTED.get()),
        )?;
        fmt(m, s)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.occsIndexed",
    decl = "Lean.Fmt.fmtConvOccsIndexed",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:44"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvOccsIndexed", boxed)]
pub fn fmt_conv_occs_indexed(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OCCS_INDEXED.get()))?;
        let nums = fmt_array(m, &args(&arg(&stx, 0)))?;
        Ok(l::fill(&nums))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.occs",
    decl = "Lean.Fmt.fmtConvOccs",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:51"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvOccs", boxed)]
pub fn fmt_conv_occs(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OCCS.get()))?;
        fmt_named_argument_term(
            m,
            arg(&stx, 0),
            arg(&stx, 1),
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.argArg",
    decl = "Lean.Fmt.fmtConvArgArg",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:57"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvArgArg", boxed)]
pub fn fmt_conv_arg_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ARG_ARG.get()))?;
        let at_tk = opt_of(&stx, 0, None)?;
        let neg_tk = opt_of(&stx, 1, None)?;
        check(is_of_kind(&arg(&stx, 2), K_NUM.get()))?;
        let at_tk = fmt_opt(m, at_tk)?;
        let neg_tk = fmt_opt(m, neg_tk)?;
        let n = fmt(m, arg(&stx, 2))?;
        Ok(l::atomic(&[at_tk, neg_tk, n]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.withAnnotateState",
    decl = "Lean.Fmt.fmtConvWithAnnotateState",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:66"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvWithAnnotateState", boxed)]
pub fn fmt_conv_with_annotate_state(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let with_annotate_state_tk = p::get_stx_arg_bang(&stx, 0)?;
        let raw_stx = p::get_stx_arg_bang(&stx, 1)?;
        let conv = p::get_stx_arg_bang(&stx, 2)?;
        let with_annotate_state_tk = fmt(m, with_annotate_state_tk)?;
        let raw_stx = fmt(m, raw_stx)?;
        let conv = fmt(m, conv)?;
        Ok(pseudo_app(&[with_annotate_state_tk, raw_stx, conv]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.arg",
    decl = "Lean.Fmt.fmtConvArgTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:76"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvArgTactic", boxed)]
pub fn fmt_conv_arg_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ARG.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_ARG_ARG.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.ext",
    decl = "Lean.Fmt.fmtConvExt",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:84"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvExt", boxed)]
pub fn fmt_conv_ext(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXT.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.change",
    decl = "Lean.Fmt.fmtConvChange",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:92"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvChange", boxed)]
pub fn fmt_conv_change(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHANGE.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.delta",
    decl = "Lean.Fmt.fmtConvDelta",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:100"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvDelta", boxed)]
pub fn fmt_conv_delta(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DELTA.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.unfold",
    decl = "Lean.Fmt.fmtConvUnfold",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:108"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvUnfold", boxed)]
pub fn fmt_conv_unfold(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNFOLD.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.clear",
    decl = "Lean.Fmt.fmtConvClear",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:116"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvClear", boxed)]
pub fn fmt_conv_clear(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLEAR.get()))?;
        let clear_tk = p::get_stx_arg_bang(&stx, 0)?;
        let clear_tk = fmt(m, clear_tk)?;
        let args = fmt_array(m, &args(&arg(&stx, 1)))?;
        let mut terms = vec![clear_tk];
        terms.extend(args);
        let format = l::PseudoApplicationFormat {
            parenthesize: true,
            ..Default::default()
        };
        Ok(l::pseudo_application(&terms, format))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convIntro___",
    decl = "Lean.Fmt.fmtConvIntro",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:124"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvIntro", boxed)]
pub fn fmt_conv_intro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INTRO.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convApply_",
    decl = "Lean.Fmt.fmtConvApply",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:132"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvApply", boxed)]
pub fn fmt_conv_apply(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APPLY.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.nestedTacticCore",
    decl = "Lean.Fmt.fmtConvNestedTacticCore",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:140"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvNestedTacticCore", boxed)]
pub fn fmt_conv_nested_tactic_core(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NESTED_TACTIC_CORE.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_TACTIC_SEQ.get()))?;
        assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.nestedTactic",
    decl = "Lean.Fmt.fmtConvNestedTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:149"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvNestedTactic", boxed)]
pub fn fmt_conv_nested_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NESTED_TACTIC.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_TACTIC_SEQ.get()))?;
        assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convTactic",
    decl = "Lean.Fmt.fmtConvTacticInTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:158"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvTacticInTactic", boxed)]
pub fn fmt_conv_tactic_in_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONV_TACTIC.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_CONV_SEQ.get()))?;
        assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convConvSeq",
    decl = "Lean.Fmt.fmtConvConvSeq",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:167"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvConvSeq", boxed)]
pub fn fmt_conv_conv_seq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONV_CONV_SEQ.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_CONV_SEQ.get()))?;
        assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.nestedConv",
    decl = "Lean.Fmt.fmtConvNestedConv",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:176"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvNestedConv", boxed)]
pub fn fmt_conv_nested_conv(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NESTED_CONV.get()))?;
        let s = arg_of(&stx, 0, K_CONV_SEQ_BRACKETED.get())?;
        fmt(m, s)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.paren",
    decl = "Lean.Fmt.fmtConvParen",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:181"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvParen", boxed)]
pub fn fmt_conv_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PAREN.get()))?;
        let s = arg_of(&stx, 1, K_CONV_SEQ.get())?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, s)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parenthesized_seq(lb_tk, s, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.allGoals",
    decl = "Lean.Fmt.fmtConvAllGoals",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:190"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvAllGoals", boxed)]
pub fn fmt_conv_all_goals(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ALL_GOALS.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_CONV_SEQ.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.anyGoals",
    decl = "Lean.Fmt.fmtConvAnyGoals",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:198"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvAnyGoals", boxed)]
pub fn fmt_conv_any_goals(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ANY_GOALS.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_CONV_SEQ.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.focus",
    decl = "Lean.Fmt.fmtConvFocus",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:206"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvFocus", boxed)]
pub fn fmt_conv_focus(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FOCUS.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_CONV_SEQ.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.failIfSuccess",
    decl = "Lean.Fmt.fmtConvFailIfSuccess",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:214"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvFailIfSuccess", boxed)]
pub fn fmt_conv_fail_if_success(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FAIL_IF_SUCCESS.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_CONV_SEQ.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convTry_",
    decl = "Lean.Fmt.fmtConvTry",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:222"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvTry", boxed)]
pub fn fmt_conv_try(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRY.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_CONV_SEQ.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convRepeat_",
    decl = "Lean.Fmt.fmtConvRepeat",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:230"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvRepeat", boxed)]
pub fn fmt_conv_repeat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPEAT.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_CONV_SEQ.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.case",
    decl = "Lean.Fmt.fmtConvCase",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:238"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvCase", boxed)]
pub fn fmt_conv_case(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASE.get()))?;
        let s = arg_of(&stx, 3, K_CONV_SEQ.get())?;
        fmt_case_declaration(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), s)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.case'",
    decl = "Lean.Fmt.fmtConvCase'",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:244"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvCase'", boxed)]
pub fn fmt_conv_case_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASE_PRIME.get()))?;
        let s = arg_of(&stx, 3, K_CONV_SEQ.get())?;
        fmt_case_declaration(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), s)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convNext__=>_",
    decl = "Lean.Fmt.fmtConvNext",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:250"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvNext", boxed)]
pub fn fmt_conv_next(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NEXT.get()))?;
        let s = arg_of(&stx, 3, K_CONV_SEQ.get())?;
        fmt_next_like(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), s)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.conv·_",
    decl = "Lean.Fmt.fmtConvDot",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:256"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvDot", boxed)]
pub fn fmt_conv_dot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DOT.get()))?;
        let s = arg_of(&stx, 1, K_CONV_SEQ.get())?;
        let dot_tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, s)?;
        Ok(p::nested(l::soft_spaced_atomic(&[dot_tk, s])))
    })
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Tactic.Conv.conv_<;>_",
    decl = "Lean.Fmt.fmtConvSeqFocus",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:264"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvSeqFocus", module = "Lean.Fmt.Formatters.Init.Conv")]
pub fn fmt_conv_seq_focus() -> InfixOperation {
    infix_operation(false, Some((1, 0, 0)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convRw__",
    decl = "Lean.Fmt.fmtConvRw",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:270"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvRw", boxed)]
pub fn fmt_conv_rw(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RW.get()))?;
        rw_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.convErw__",
    decl = "Lean.Fmt.fmtConvErw",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:275"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvErw", boxed)]
pub fn fmt_conv_erw(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ERW.get()))?;
        rw_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.rewrite",
    decl = "Lean.Fmt.fmtConvRewrite",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:280"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvRewrite", boxed)]
pub fn fmt_conv_rewrite(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REWRITE.get()))?;
        rw_like(m, &stx)
    })
}

/// `tk $cfg:optConfig $rules:rwRuleSeq`
fn rw_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let rules = arg_of(stx, 2, K_RW_RULE_SEQ.get())?;
    fmt_rw_like(m, arg(stx, 0), Some(cfg), rules, None)
}

/// `tk $cfg:optConfig $[$disch:discharger]? $[only%$only?]? $[[%$lbTk? $args?,* ]%$rbTk?]?`, or
/// without the discharger (`with_discharger` false).
fn simp_like(m: &mut FmtM<'_>, stx: &Syntax, with_discharger: bool) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let (disch, rest) = if with_discharger {
        (opt_of(stx, 2, Some(K_DISCHARGER.get()))?, 3)
    } else {
        (None, 2)
    };
    let only = opt_of(stx, rest, None)?;
    let (lb_tk, args_, rb_tk) = match opt_group(stx, rest + 1, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    };
    fmt_simp_like(
        m,
        &[arg(stx, 0)],
        cfg,
        disch,
        only,
        lb_tk,
        args_,
        rb_tk,
        None,
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.simp",
    decl = "Lean.Fmt.fmtConvSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:286"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvSimp", boxed)]
pub fn fmt_conv_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.dsimp",
    decl = "Lean.Fmt.fmtConvDSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:293"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvDSimp", boxed)]
pub fn fmt_conv_d_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMP.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.simpTrace",
    decl = "Lean.Fmt.fmtConvSimpTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:300"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvSimpTrace", boxed)]
pub fn fmt_conv_simp_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_TRACE.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.dsimpTrace",
    decl = "Lean.Fmt.fmtConvDSimpTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:307"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvDSimpTrace", boxed)]
pub fn fmt_conv_d_simp_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMP_TRACE.get()))?;
        simp_like(m, &stx, false)
    })
}

/// `tk $[$occs?:occs]? $t:term`: the keyword with its occurrences, applied to the term.
fn keyword_with_occs(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let occs = opt_of(stx, 1, Some(K_OCCS.get()))?;
    let tk = fmt(m, arg(stx, 0))?;
    let occs = fmt_opt(m, occs)?;
    let head = pseudo_app(&[tk, occs]);
    let t = fmt(m, arg(stx, 2))?;
    Ok(pseudo_app(&[head, t]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.pattern",
    decl = "Lean.Fmt.fmtConvPattern",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:313"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvPattern", boxed)]
pub fn fmt_conv_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PATTERN.get()))?;
        keyword_with_occs(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.extractLets",
    decl = "Lean.Fmt.fmtConvExtractLets",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:323"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvExtractLets", boxed)]
pub fn fmt_conv_extract_lets(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXTRACT_LETS.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        fmt_extract_lets_like(m, arg(&stx, 0), cfg, &args(&arg(&stx, 2)), None)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.liftLets",
    decl = "Lean.Fmt.fmtConvLiftLets",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:328"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvLiftLets", boxed)]
pub fn fmt_conv_lift_lets(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIFT_LETS.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        fmt_lift_lets_like(m, arg(&stx, 0), cfg)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.enterPattern",
    decl = "Lean.Fmt.fmtConvEnterPattern",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:333"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvEnterPattern", boxed)]
pub fn fmt_conv_enter_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENTER_PATTERN.get()))?;
        keyword_with_occs(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.enterArg",
    decl = "Lean.Fmt.fmtConvEnterArg",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:343"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvEnterArg", boxed)]
pub fn fmt_conv_enter_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENTER_ARG.get()))?;
        let x = arg(&stx, 0);
        check(
            is_of_kind(&x, K_BINDER_IDENT.get())
                || is_of_kind(&x, K_ARG_ARG.get())
                || is_of_kind(&x, K_ENTER_PATTERN.get()),
        )?;
        fmt(m, x)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.enter",
    decl = "Lean.Fmt.fmtConvEnter",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:350"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvEnter", boxed)]
pub fn fmt_conv_enter(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENTER.get()))?;
        let enter_tk = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let args_ = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let args_ = l::collection(lb_tk, ",", args_, rb_tk, l::ArrayLitFormat::default());
        Ok(pseudo_app(&[enter_tk, args_]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.first",
    decl = "Lean.Fmt.fmtConvFirst",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:361"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvFirst", boxed)]
pub fn fmt_conv_first(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIRST.get()))?;
        let (mut bar_tks, mut convs) = (Vec::new(), Vec::new());
        for alt in args(&arg(&stx, 1)) {
            check(is_of_kind(&alt, K_GROUP.get()))?;
            bar_tks.push(arg(&alt, 0));
            convs.push(arg_of(&alt, 1, K_CONV_SEQ.get())?);
        }
        fmt_alts_tactic(m, arg(&stx, 0), &bar_tks, &convs)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Conv.conv",
    decl = "Lean.Fmt.fmtConvTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Conv.lean:366"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvTactic", boxed)]
pub fn fmt_conv_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONV.get()))?;
        let (at_tk, id) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg_of(&g, 1, K_IDENT.get())?)),
            None => (None, None),
        };
        let (in_tk, occs, t) = match opt_group(&stx, 2, 3)? {
            Some(g) => (
                Some(arg(&g, 0)),
                opt_of(&g, 1, Some(K_OCCS.get()))?,
                Some(arg(&g, 2)),
            ),
            None => (None, None, None),
        };
        let s = arg_of(&stx, 4, K_CONV_SEQ.get())?;
        let conv_tk = fmt(m, arg(&stx, 0))?;
        let at_tk = fmt_opt(m, at_tk)?;
        let id = fmt_opt(m, id)?;
        let in_tk = fmt_opt(m, in_tk)?;
        let occs = fmt_opt(m, occs)?;
        let in_lhs = pseudo_app(&[in_tk, occs]);
        let t = fmt_opt(m, t)?;
        let arrow_tk = fmt(m, arg(&stx, 3))?;
        let s = fmt(m, s)?;
        let at = l::keyword_prefixed_term(at_tk, id, l::KeywordPrefixedTermFormat::Sticky);
        let in_ = l::keyword_prefixed_term(in_lhs, t, l::KeywordPrefixedTermFormat::Sticky);
        let lhs = l::blocks(
            &[conv_tk.into(), at.into(), in_.into()],
            l::BlocksFormat::default(),
        );
        Ok(l::assignment_declaration(lhs, arrow_tk, s, false))
    })
}
