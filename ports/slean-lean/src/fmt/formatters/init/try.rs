//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Try.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::{
    fmt_alts_tactic, fmt_decl_with_modifiers, fmt_named_argument_term_q, tactic_opt_config_items,
};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_TRY_TRACE = "Lean.Parser.Tactic.tryTrace";
    K_TRY_TRACE_WITH = "Lean.Parser.Tactic.tryTraceWith";
    K_ATTEMPT_ALL = "Lean.Parser.Tactic.attemptAll";
    K_ATTEMPT_ALL_PAR = "Lean.Parser.Tactic.attemptAllPar";
    K_FIRST_PAR = "Lean.Parser.Tactic.firstPar";
    K_TRY_RESULT = "Lean.Parser.Tactic.tryResult";
    K_REGISTER_TRY_TACTIC = "Lean.Parser.Command.registerTryTactic";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_NUM = "num";
    K_GROUP = "group";
}

/// `tk $[|%$barTks $tacticSeqs:tacticSeq]*`: each alternative a `group` node.
fn alts_tactic(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let (mut bar_tks, mut tactic_seqs) = (Vec::new(), Vec::new());
    for alt in args(&arg(stx, 1)) {
        check(is_of_kind(&alt, K_GROUP.get()))?;
        bar_tks.push(arg(&alt, 0));
        tactic_seqs.push(arg_of(&alt, 1, K_TACTIC_SEQ.get())?);
    }
    fmt_alts_tactic(m, arg(stx, 0), &bar_tks, &tactic_seqs)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tryTrace",
    decl = "Lean.Fmt.fmtTryTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Try.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTryTrace", boxed)]
pub fn fmt_try_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRY_TRACE.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let try_tk = fmt(m, arg(&stx, 0))?;
        let cfg = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
        let mut terms = vec![try_tk];
        terms.extend(cfg);
        Ok(l::pseudo_application(
            &terms,
            l::PseudoApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tryTraceWith",
    decl = "Lean.Fmt.fmtTryTraceWith",
    lean_src = "Lean/Fmt/Formatters/Init/Try.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTryTraceWith", boxed)]
pub fn fmt_try_trace_with(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRY_TRACE_WITH.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let seq = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        let try_tk = fmt(m, arg(&stx, 0))?;
        let cfg = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
        let arrow_tk = fmt(m, arg(&stx, 2))?;
        let seq = fmt(m, seq)?;
        let mut terms = vec![try_tk];
        terms.extend(cfg);
        let signature = l::pseudo_application(&terms, l::PseudoApplicationFormat::default());
        Ok(l::assignment_declaration(signature, arrow_tk, seq, false))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.attemptAll",
    decl = "Lean.Fmt.fmtAttemptAll",
    lean_src = "Lean/Fmt/Formatters/Init/Try.lean:37"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAttemptAll", boxed)]
pub fn fmt_attempt_all(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ATTEMPT_ALL.get()))?;
        alts_tactic(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.attemptAllPar",
    decl = "Lean.Fmt.fmtAttemptAllPar",
    lean_src = "Lean/Fmt/Formatters/Init/Try.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAttemptAllPar", boxed)]
pub fn fmt_attempt_all_par(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ATTEMPT_ALL_PAR.get()))?;
        alts_tactic(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.firstPar",
    decl = "Lean.Fmt.fmtFirstPar",
    lean_src = "Lean/Fmt/Formatters/Init/Try.lean:49"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFirstPar", boxed)]
pub fn fmt_first_par(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIRST_PAR.get()))?;
        alts_tactic(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tryResult",
    decl = "Lean.Fmt.fmtTryResult",
    lean_src = "Lean/Fmt/Formatters/Init/Try.lean:55"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTryResult", boxed)]
pub fn fmt_try_result(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRY_RESULT.get()))?;
        let try_suggestions_tk = fmt(m, arg(&stx, 0))?;
        let tactics = fmt_array(m, &args(&arg(&stx, 1)))?;
        let mut terms = vec![try_suggestions_tk];
        terms.extend(tactics);
        Ok(l::pseudo_application(
            &terms,
            l::PseudoApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.registerTryTactic",
    decl = "Lean.Fmt.fmtRegisterTryTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Try.lean:63"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterTryTactic", boxed)]
pub fn fmt_register_try_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_TRY_TACTIC.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let (lb_tk, priority_tk, colon_eq_tk, priority, rb_tk) = match opt_group(&stx, 2, 5)? {
            Some(g) => (
                Some(arg(&g, 0)),
                Some(arg(&g, 1)),
                Some(arg(&g, 2)),
                Some(arg_of(&g, 3, K_NUM.get())?),
                Some(arg(&g, 4)),
            ),
            None => (None, None, None, None, None),
        };
        let seq = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        let register_tk = fmt(m, arg(&stx, 1))?;
        let priority_param =
            fmt_named_argument_term_q(m, lb_tk, priority_tk, colon_eq_tk, priority, rb_tk)?;
        let seq = fmt(m, seq)?;
        let keyword = l::pseudo_application(
            &[register_tk, priority_param],
            l::PseudoApplicationFormat::default(),
        );
        let decl = l::keyword_prefixed_seq(keyword, seq, l::KeywordPrefixedSeqFormat::NonSticky);
        fmt_decl_with_modifiers(m, doc_comment, None, &[], decl)
    })
}
