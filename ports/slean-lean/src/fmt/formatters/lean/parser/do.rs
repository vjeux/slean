//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Do.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::basic::get_line_infos;
use crate::fmt::common_formatters::{
    fmt_named_argument_term, fmt_named_argument_term_q, fmt_seq, fmt_term_instruction,
};
use crate::fmt::formatters::lean::parser::term::{fmt_full_let_rec_decl, fmt_pat_signature};
use crate::fmt::formatters::prelude::*;
use crate::fmt::primitives::{Component, Sep};
use lean_types::lean::fmt::fmt_m::attribute::{
    Conditional, ConditionalApi as _, ElseIf, ElseIfApi as _,
};
use lean_types::{Option as LOption, OptionApi as _};

crate::static_name! {
    K_NESTED_ACTION = "Lean.Parser.Term.nestedAction";
    K_DO_EXPR = "Lean.Parser.Term.doExpr";
    K_DO_SEQ_ITEM = "Lean.Parser.Term.doSeqItem";
    K_DO_SEQ_INDENT = "Lean.Parser.Term.doSeqIndent";
    K_DO_SEQ_BRACKETED = "Lean.Parser.Term.doSeqBracketed";
    K_DO = "Lean.Parser.Term.do";
    K_TERM_RETURN = "Lean.Parser.Term.termReturn";
    K_DO_RETURN = "Lean.Parser.Term.doReturn";
    K_DO_DBG_TRACE = "Lean.Parser.Term.doDbgTrace";
    K_DO_ASSERT = "Lean.Parser.Term.doAssert";
    K_DO_DEBUG_ASSERT = "Lean.Parser.Term.doDebugAssert";
    K_DO_REPEAT = "Lean.Parser.Term.doRepeat";
    K_DO_LET = "Lean.Parser.Term.doLet";
    K_DO_HAVE = "Lean.Parser.Term.doHave";
    K_DO_ID_DECL = "Lean.Parser.Term.doIdDecl";
    K_DO_PAT_DECL = "Lean.Parser.Term.doPatDecl";
    K_DO_LET_ARROW = "Lean.Parser.Term.doLetArrow";
    K_DO_LET_ELSE = "Lean.Parser.Term.doLetElse";
    K_DO_LET_EXPR = "Lean.Parser.Term.doLetExpr";
    K_DO_LET_META_EXPR = "Lean.Parser.Term.doLetMetaExpr";
    K_DO_LET_REC = "Lean.Parser.Term.doLetRec";
    K_LET_ID_DECL_NO_BINDERS = "Lean.Parser.Term.letIdDeclNoBinders";
    K_DO_REASSIGN = "Lean.Parser.Term.doReassign";
    K_DO_REASSIGN_ARROW = "Lean.Parser.Term.doReassignArrow";
    K_DO_IF_PROP = "Lean.Parser.Term.doIfProp";
    K_DO_IF_LET = "Lean.Parser.Term.doIfLet";
    K_DO_IF_LET_PURE = "Lean.Parser.Term.doIfLetPure";
    K_DO_IF_LET_BIND = "Lean.Parser.Term.doIfLetBind";
    K_DO_IF = "Lean.Parser.Term.doIf";
    K_DO_UNLESS = "Lean.Parser.Term.doUnless";
    K_TERM_UNLESS = "Lean.Parser.Term.termUnless";
    K_DO_FOR_DECL = "Lean.Parser.Term.doForDecl";
    K_DO_FOR = "Lean.Parser.Term.doFor";
    K_TERM_FOR = "Lean.Parser.Term.termFor";
    K_DEPENDENT_PARAM = "Lean.Parser.Term.dependentParam";
    K_DO_MATCH = "Lean.Parser.Term.doMatch";
    K_DO_MATCH_EXPR = "Lean.Parser.Term.doMatchExpr";
    K_DO_CATCH = "Lean.Parser.Term.doCatch";
    K_DO_CATCH_MATCH = "Lean.Parser.Term.doCatchMatch";
    K_DO_FINALLY = "Lean.Parser.Term.doFinally";
    K_DO_TRY = "Lean.Parser.Term.doTry";
    K_TERM_TRY = "Lean.Parser.Term.termTry";
    K_DO_FORWARD = "Lean.Parser.Term.doForward";
    K_DO_WHILE = "Lean.Parser.Term.doWhile";
    K_DO_REPEAT_UNTIL = "Lean.Parser.Term.doRepeatUntil";
    K_DO_NESTED = "Lean.Parser.Term.doNested";
    K_LET_CONFIG = "Lean.Parser.Term.letConfig";
    K_LET_DECL = "Lean.Parser.Term.letDecl";
    K_LET_PAT_DECL = "Lean.Parser.Term.letPatDecl";
    K_LET_REC_DECLS = "Lean.Parser.Term.letRecDecls";
    K_LET_ID = "Lean.Parser.Term.letId";
    K_TYPE_SPEC = "Lean.Parser.Term.typeSpec";
    K_MATCH_EXPR_PAT = "Lean.Parser.Term.matchExprPat";
    K_MATCH_EXPR_ALTS = "Lean.Parser.Term.matchExprAlts";
    K_MATCH_ALTS = "Lean.Parser.Term.matchAlts";
    K_MOTIVE = "Lean.Parser.Term.motive";
    K_GENERALIZING_PARAM = "Lean.Parser.Term.generalizingParam";
    K_IDENT = "ident";
    K_GROUP = "group";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `{ allowFlattening := false }`
fn non_flattening() -> l::KeywordSeparatedFormat {
    l::KeywordSeparatedFormat {
        allow_flattening: false,
        nested_rhs: true,
    }
}

/// `{ allowFlattening := false, nestedRhs := false }`
fn non_flattening_unnested() -> l::KeywordSeparatedFormat {
    l::KeywordSeparatedFormat {
        allow_flattening: false,
        nested_rhs: false,
    }
}

/// The optional `typeSpec` node `:%$typeAscriptionTk? $type?:term` at argument `i`: the
/// type-ascription token and the type.
fn type_spec(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    match opt_of(stx, i, Some(K_TYPE_SPEC.get()))? {
        Some(spec) => Ok((Some(arg(&spec, 0)), Some(arg(&spec, 1)))),
        None => Ok((None, None)),
    }
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.nestedAction",
    decl = "Lean.Fmt.fmtNestedAction",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:20"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNestedAction", boxed)]
pub fn fmt_nested_action(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NESTED_ACTION.get()))?;
        let left_arrow_tk = fmt(m, arg(&stx, 0))?;
        let elem = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            left_arrow_tk,
            elem,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doExpr",
    decl = "Lean.Fmt.fmtDoExpr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoExpr", boxed)]
pub fn fmt_do_expr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_EXPR.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

/// `fmtDoSeqItems`: the `doSeqItem`s `$elem:doElem $[;%$semicolonTk?]?` as a `;`-separated
/// sequence, a missing separator being an empty null node.
pub fn fmt_do_seq_items(m: &mut FmtM<'_>, items: &[Syntax]) -> R<TaggedDoc> {
    let mut seq = Vec::with_capacity(2 * items.len());
    for item in items {
        check(is_of_kind(item, K_DO_SEQ_ITEM.get()))?;
        let elem = arg(item, 0);
        let semicolon_tk = opt_of(item, 1, None)?.unwrap_or_else(|| {
            slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::new())
        });
        seq.push(elem);
        seq.push(semicolon_tk);
    }
    fmt_seq(m, ";", &seq, Some(K_DO_NESTED.get().clone()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doSeqIndent",
    decl = "Lean.Fmt.fmtDoSeqIndent",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:42"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoSeqIndent", boxed)]
pub fn fmt_do_seq_indent(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_SEQ_INDENT.get()))?;
        fmt_do_seq_items(m, &args(&arg(&stx, 0)))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doSeqBracketed",
    decl = "Lean.Fmt.fmtDoSeqBracketed",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoSeqBracketed", boxed)]
pub fn fmt_do_seq_bracketed(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_SEQ_BRACKETED.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let items = fmt_do_seq_items(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::bracketed(
            lb_tk,
            items,
            rb_tk,
            l::BracketFormat::sparse(p::hard_nl()),
        ))
    })
}

/// `tk s`, `s` a `doSeq`: a keyword-prefixed sequence.
fn keyword_prefixed_seq(
    m: &mut FmtM<'_>,
    stx: &Syntax,
    seq: usize,
    format: l::KeywordPrefixedSeqFormat,
) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let seq = fmt(m, arg(stx, seq))?;
    Ok(l::keyword_prefixed_seq(tk, seq, format))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.do",
    decl = "Lean.Fmt.fmtDo",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:59"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDo", boxed)]
pub fn fmt_do(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO.get()))?;
        keyword_prefixed_seq(m, &stx, 1, l::KeywordPrefixedSeqFormat::Sticky)
    })
}

/// `return%$returnTk $[$e?:term]?`
fn return_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let e = opt_of(stx, 1, None)?;
    let return_tk = fmt(m, arg(stx, 0))?;
    let e = fmt_opt(m, e)?;
    Ok(p::with_position(pseudo_app(&[return_tk, e])))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.termReturn",
    decl = "Lean.Fmt.fmtTermReturn",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:67"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermReturn", boxed)]
pub fn fmt_term_return(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_RETURN.get()))?;
        return_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doBreak",
    decl = "Lean.Fmt.fmtDoBreak",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:75"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoBreak", boxed)]
pub fn fmt_do_break(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doContinue",
    decl = "Lean.Fmt.fmtDoContinue",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:78"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoContinue", boxed)]
pub fn fmt_do_continue(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doReturn",
    decl = "Lean.Fmt.fmtDoReturn",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:81"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoReturn", boxed)]
pub fn fmt_do_return(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_RETURN.get()))?;
        return_like(m, &stx)
    })
}

/// `tk e`: a keyword applied to the syntax at argument 1.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let e = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, e]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doDbgTrace",
    decl = "Lean.Fmt.fmtDoDbgTrace",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:89"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoDbgTrace", boxed)]
pub fn fmt_do_dbg_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_DBG_TRACE.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doAssert",
    decl = "Lean.Fmt.fmtDoAssert",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:97"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoAssert", boxed)]
pub fn fmt_do_assert(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_ASSERT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doDebugAssert",
    decl = "Lean.Fmt.fmtDoDebugAssert",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:105"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoDebugAssert", boxed)]
pub fn fmt_do_debug_assert(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_DEBUG_ASSERT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doRepeat",
    decl = "Lean.Fmt.fmtDoRepeat",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:113"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoRepeat", boxed)]
pub fn fmt_do_repeat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_REPEAT.get()))?;
        check(matches_null(&arg(&stx, 1), 0))?;
        check(matches_null(&arg(&stx, 2), 0))?;
        keyword_prefixed_seq(m, &stx, 3, l::KeywordPrefixedSeqFormat::NonSticky)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doLet",
    decl = "Lean.Fmt.fmtDoLet",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:121"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoLet", boxed)]
pub fn fmt_do_let(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_LET.get()))?;
        let mut_tk = opt_of(&stx, 1, None)?;
        let cfg = arg_of(&stx, 2, K_LET_CONFIG.get())?;
        let decl = arg_of(&stx, 3, K_LET_DECL.get())?;
        let let_tk = fmt(m, arg(&stx, 0))?;
        let mut_tk = fmt_opt(m, mut_tk)?;
        let cfg = fmt(m, cfg)?;
        let decl = fmt(m, decl)?;
        let kw = l::spaced_atomic(&[let_tk, mut_tk]);
        Ok(l::let_decl(kw, cfg, decl, l::LetTermFormat::default()))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doHave",
    decl = "Lean.Fmt.fmtDoHave",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:132"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoHave", boxed)]
pub fn fmt_do_have(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_HAVE.get()))?;
        let cfg = arg_of(&stx, 1, K_LET_CONFIG.get())?;
        let decl = arg_of(&stx, 2, K_LET_DECL.get())?;
        let have_tk = fmt(m, arg(&stx, 0))?;
        let cfg = fmt(m, cfg)?;
        let decl = fmt(m, decl)?;
        Ok(l::let_decl(have_tk, cfg, decl, l::LetTermFormat::default()))
    })
}

/// `fmtDoLetElseLike`: attaches the `| <elseSeq>` clause of a `let … | …` instruction to `decl`,
/// then the instruction to the rest of its block.
pub fn fmt_do_let_else_like(
    m: &mut FmtM<'_>,
    decl: TaggedDoc,
    decl_components: &[Syntax],
    pipe_tk_q: Option<Syntax>,
    else_seq_q: Option<Syntax>,
    body_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let mut instruction_components = decl_components.to_vec();
    instruction_components.extend(pipe_tk_q.clone());
    instruction_components.extend(else_seq_q.clone());
    let pipe_tk_q = fmt_opt(m, pipe_tk_q)?;
    let else_seq_q = fmt_opt(m, else_seq_q)?;
    let else_clause_q = p::nested(l::soft_spaced_atomic(&[pipe_tk_q, else_seq_q]));
    let instruction = if !p::is_always_empty(&else_clause_q) {
        l::match_declaration(decl, else_clause_q)
    } else {
        decl
    };
    let Some(body) = body_q else {
        return Ok(p::with_position(instruction));
    };
    fmt_term_instruction(m, instruction, &instruction_components, None, body)
}

/// `fmtWithDoIdDecl`: formats `<kws> <cfg> <id> : <type> ← <elem>`.
pub fn fmt_with_do_id_decl(
    m: &mut FmtM<'_>,
    kws: &[Syntax],
    cfg_q: Option<Syntax>,
    id_decl: Syntax,
) -> R<TaggedDoc> {
    check(is_of_kind(&id_decl, K_DO_ID_DECL.get()))?;
    let id = arg_of(&id_decl, 0, K_IDENT.get())?;
    let (type_ascription_tk, type_) = type_spec(&id_decl, 1)?;
    let kws = fmt_array(m, kws)?;
    let cfg_q = fmt_opt(m, cfg_q)?;
    let id = fmt(m, id)?;
    let type_ascription_tk = fmt_opt(m, type_ascription_tk)?;
    let type_ = fmt_opt(m, type_)?;
    let left_arrow_tk = fmt(m, arg(&id_decl, 2))?;
    let elem = fmt(m, arg(&id_decl, 3))?;
    let kws = l::spaced_atomic(&kws);
    let signature = l::local_signature(&[id], &[], type_ascription_tk, type_);
    let decl = l::assignment_declaration(signature, left_arrow_tk, elem, false);
    Ok(l::let_decl(kws, cfg_q, decl, l::LetTermFormat::default()))
}

/// `fmtWithDoPatDecl`: formats `<kws> <cfg> <pat> : <type> ← <elem> | <elseSeq> <body>`.
pub fn fmt_with_do_pat_decl(
    m: &mut FmtM<'_>,
    kws: &[Syntax],
    cfg_q: Option<Syntax>,
    pat_decl: Syntax,
) -> R<TaggedDoc> {
    check(is_of_kind(&pat_decl, K_DO_PAT_DECL.get()))?;
    let pat = arg(&pat_decl, 0);
    let (type_ascription_tk, type_) = type_spec(&pat_decl, 1)?;
    let (pipe_tk, else_seq, body) = match opt_group(&pat_decl, 4, 3)? {
        Some(g) => (
            Some(arg(&g, 0)),
            Some(arg_of(&g, 1, K_DO_SEQ_INDENT.get())?),
            opt_of(&g, 2, Some(K_DO_SEQ_INDENT.get()))?,
        ),
        None => (None, None, None),
    };
    let left_arrow_tk = arg(&pat_decl, 2);
    let elem = arg(&pat_decl, 3);
    let mut decl_components = kws.to_vec();
    decl_components.extend(cfg_q.clone());
    decl_components.push(pat.clone());
    decl_components.extend(type_ascription_tk.clone());
    decl_components.extend(type_.clone());
    decl_components.push(left_arrow_tk.clone());
    decl_components.push(elem.clone());
    let kws = fmt_array(m, kws)?;
    let cfg_q = fmt_opt(m, cfg_q)?;
    let signature = fmt_pat_signature(m, pat, type_ascription_tk, type_)?;
    let left_arrow_tk = fmt(m, left_arrow_tk)?;
    let elem = fmt(m, elem)?;
    let kws = l::spaced_atomic(&kws);
    let decl = l::assignment_declaration(signature, left_arrow_tk, elem, false);
    let full_decl = l::let_decl(kws, cfg_q, decl, l::LetTermFormat::default());
    fmt_do_let_else_like(m, full_decl, &decl_components, pipe_tk, else_seq, body)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doLetArrow",
    decl = "Lean.Fmt.fmtDoLetArrow",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:199"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoLetArrow", boxed)]
pub fn fmt_do_let_arrow(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_LET_ARROW.get()))?;
        let mut_tk = opt_of(&stx, 1, None)?;
        let cfg = arg_of(&stx, 2, K_LET_CONFIG.get())?;
        let decl = arg(&stx, 3);
        let mut kws = vec![arg(&stx, 0)];
        kws.extend(mut_tk);
        if is_of_kind(&decl, K_DO_ID_DECL.get()) {
            fmt_with_do_id_decl(m, &kws, Some(cfg), decl)
        } else {
            check(is_of_kind(&decl, K_DO_PAT_DECL.get()))?;
            fmt_with_do_pat_decl(m, &kws, Some(cfg), decl)
        }
    })
}

/// `let_expr%$letExprTk $pat:matchExprPat <sep>%$sepTk $value:term |%$pipeTk
/// $elseSeq:doSeqIndent $[$body?:doSeqIndent]?`
fn let_expr_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let pat = arg_of(stx, 1, K_MATCH_EXPR_PAT.get())?;
    let else_seq = arg_of(stx, 5, K_DO_SEQ_INDENT.get())?;
    let body = opt_of(stx, 6, Some(K_DO_SEQ_INDENT.get()))?;
    let (let_expr_tk, sep_tk, value) = (arg(stx, 0), arg(stx, 2), arg(stx, 3));
    let decl_components = [
        let_expr_tk.clone(),
        pat.clone(),
        sep_tk.clone(),
        value.clone(),
    ];
    let let_expr_tk = fmt(m, let_expr_tk)?;
    let pat = fmt(m, pat)?;
    let sep_tk = fmt(m, sep_tk)?;
    let value = fmt(m, value)?;
    let assignment = l::assignment_declaration(pat, sep_tk, value, false);
    let decl = l::let_decl(
        let_expr_tk,
        p::empty(),
        assignment,
        l::LetTermFormat::default(),
    );
    fmt_do_let_else_like(
        m,
        decl,
        &decl_components,
        Some(arg(stx, 4)),
        Some(else_seq),
        body,
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doLetElse",
    decl = "Lean.Fmt.fmtDoLetElse",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:207"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoLetElse", boxed)]
pub fn fmt_do_let_else(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_LET_ELSE.get()))?;
        let mut_tk = opt_of(&stx, 1, None)?;
        let cfg = arg_of(&stx, 2, K_LET_CONFIG.get())?;
        let else_seq = arg_of(&stx, 7, K_DO_SEQ_INDENT.get())?;
        let body = opt_of(&stx, 8, Some(K_DO_SEQ_INDENT.get()))?;
        let (let_tk, pat, colon_eq_tk, value) =
            (arg(&stx, 0), arg(&stx, 3), arg(&stx, 4), arg(&stx, 5));
        let mut decl_components = vec![let_tk.clone()];
        decl_components.extend(mut_tk.clone());
        decl_components.extend([cfg.clone(), pat.clone(), colon_eq_tk.clone(), value.clone()]);
        let let_tk = fmt(m, let_tk)?;
        let mut_tk = fmt_opt(m, mut_tk)?;
        let cfg = fmt(m, cfg)?;
        let pat = fmt(m, pat)?;
        let colon_eq_tk = fmt(m, colon_eq_tk)?;
        let value = fmt(m, value)?;
        let kw = l::spaced_atomic(&[let_tk, mut_tk]);
        let assignment = l::assignment_declaration(pat, colon_eq_tk, value, false);
        let decl = l::let_decl(kw, cfg, assignment, l::LetTermFormat::default());
        fmt_do_let_else_like(
            m,
            decl,
            &decl_components,
            Some(arg(&stx, 6)),
            Some(else_seq),
            body,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doLetExpr",
    decl = "Lean.Fmt.fmtDoLetExpr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:225"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoLetExpr", boxed)]
pub fn fmt_do_let_expr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_LET_EXPR.get()))?;
        let_expr_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doLetMetaExpr",
    decl = "Lean.Fmt.fmtDoLetMetaExpr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:240"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoLetMetaExpr", boxed)]
pub fn fmt_do_let_meta_expr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_LET_META_EXPR.get()))?;
        let_expr_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doLetRec",
    decl = "Lean.Fmt.fmtDoLetRec",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:255"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoLetRec", boxed)]
pub fn fmt_do_let_rec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_LET_REC.get()))?;
        // `let rec` is a `group` node.
        let let_rec = arg_of(&stx, 0, K_GROUP.get())?;
        let decls = arg_of(&stx, 1, K_LET_REC_DECLS.get())?;
        fmt_full_let_rec_decl(m, &[arg(&let_rec, 0), arg(&let_rec, 1)], decls)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letIdDeclNoBinders",
    decl = "Lean.Fmt.fmtLetIdDeclNoBinders",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:261"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetIdDeclNoBinders", boxed)]
pub fn fmt_let_id_decl_no_binders(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_ID_DECL_NO_BINDERS.get()))?;
        // `$letId:ident` is the `ident` of a `letId` node, followed by its empty binders.
        let let_id = arg_of(&stx, 0, K_LET_ID.get())?;
        let let_id = arg_of(&let_id, 0, K_IDENT.get())?;
        check(matches_null(&arg(&stx, 1), 0))?;
        let (type_ascription_tk, type_) = type_spec(&stx, 2)?;
        let let_id = fmt(m, let_id)?;
        let type_ascription_tk = fmt_opt(m, type_ascription_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let colon_eq_tk = fmt(m, arg(&stx, 3))?;
        let body = fmt(m, arg(&stx, 4))?;
        let signature = l::local_signature(&[let_id], &[], type_ascription_tk, type_);
        Ok(l::assignment_declaration(
            signature,
            colon_eq_tk,
            body,
            false,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doReassign",
    decl = "Lean.Fmt.fmtDoReassign",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:274"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoReassign", boxed)]
pub fn fmt_do_reassign(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_REASSIGN.get()))?;
        let decl = arg(&stx, 0);
        check(
            is_of_kind(&decl, K_LET_ID_DECL_NO_BINDERS.get())
                || is_of_kind(&decl, K_LET_PAT_DECL.get()),
        )?;
        fmt(m, decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doReassignArrow",
    decl = "Lean.Fmt.fmtDoReassignArrow",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:280"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoReassignArrow", boxed)]
pub fn fmt_do_reassign_arrow(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_REASSIGN_ARROW.get()))?;
        let decl = arg(&stx, 0);
        if is_of_kind(&decl, K_DO_ID_DECL.get()) {
            fmt_with_do_id_decl(m, &[], None, decl)
        } else {
            check(is_of_kind(&decl, K_DO_PAT_DECL.get()))?;
            fmt_with_do_pat_decl(m, &[], None, decl)
        }
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doIfProp",
    decl = "Lean.Fmt.fmtDoIfProp",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:286"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoIfProp", boxed)]
pub fn fmt_do_if_prop(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_IF_PROP.get()))?;
        let (h, colon_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let h = fmt_opt(m, h)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let c = fmt(m, arg(&stx, 1))?;
        Ok(l::type_ascription(
            h,
            colon_tk,
            c,
            l::InfixOperatorFormat::dense(),
        ))
    })
}

/// `fmtDoIfLetLike`: formats `<let> <pat> <sep> <value>` in an `if let`.
pub fn fmt_do_if_let_like(
    m: &mut FmtM<'_>,
    let_tk: Syntax,
    pat: Syntax,
    sep_tk: Syntax,
    value: Syntax,
) -> R<TaggedDoc> {
    let let_tk = fmt(m, let_tk)?;
    let pat = fmt(m, pat)?;
    let sep_tk = fmt(m, sep_tk)?;
    let value = fmt(m, value)?;
    let assignment = l::assignment_declaration(pat, sep_tk, value, false);
    Ok(l::let_decl(
        let_tk,
        p::empty(),
        assignment,
        l::LetTermFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doIfLet",
    decl = "Lean.Fmt.fmtDoIfLet",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:303"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoIfLet", boxed)]
pub fn fmt_do_if_let(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_IF_LET.get()))?;
        // `:= $value` is a `doIfLetPure` node, `← $value` a `doIfLetBind` node.
        let rhs = arg(&stx, 2);
        check(
            is_of_kind(&rhs, K_DO_IF_LET_PURE.get()) || is_of_kind(&rhs, K_DO_IF_LET_BIND.get()),
        )?;
        fmt_do_if_let_like(m, arg(&stx, 0), arg(&stx, 1), arg(&rhs, 0), arg(&rhs, 1))
    })
}

/// The components of a `doIf`'s quotation pattern `if%$ifTk $cond:doIfCond then%$thenTk
/// $thenBlock:doSeq $[else%$elseIfElseTks if%$elseIfIfTks $elseIfConds:doIfCond
/// then%$elseIfThenTks $elseIfBlocks:doSeq]* $[else%$elseTk? $elseBody?:doSeq]?`, if it matches:
/// each `else if` is a `group` node whose first argument is the `else if` `group` node.
fn do_if_parts(stx: &Syntax) -> Option<(Vec<[Syntax; 5]>, Option<Syntax>, Option<Syntax>)> {
    if !is_of_kind(stx, K_DO_IF.get()) {
        return None;
    }
    let mut else_ifs = Vec::new();
    for else_if in args(&arg(stx, 4)) {
        if !is_of_kind(&else_if, K_GROUP.get()) {
            return None;
        }
        let else_if_tks = arg(&else_if, 0);
        if !is_of_kind(&else_if_tks, K_GROUP.get()) {
            return None;
        }
        else_ifs.push([
            arg(&else_if_tks, 0),
            arg(&else_if_tks, 1),
            arg(&else_if, 1),
            arg(&else_if, 2),
            arg(&else_if, 3),
        ]);
    }
    let else_clause = arg(stx, 5);
    let (else_tk, else_body) = if is_none(&else_clause) {
        (None, None)
    } else if matches_null(&else_clause, 2) {
        (Some(arg(&else_clause, 0)), Some(arg(&else_clause, 1)))
    } else {
        return None;
    };
    Some((else_ifs, else_tk, else_body))
}

#[lean_obj::builtin_conditional_fmt(
    "Lean.Parser.Term.doIf",
    decl = "Lean.Fmt.fmtDoIf",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:311"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoIf", boxed)]
pub fn fmt_do_if(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| -> R<LOption<Conditional>> {
        let Some((else_if_parts, else_tk, else_body)) = do_if_parts(&stx) else {
            return Ok(LOption::none());
        };
        let cond = fmt(m, arg(&stx, 1))?;
        let mut else_ifs = Vec::with_capacity(else_if_parts.len());
        for [else_tk, if_tk, cond, then_tk, then_block] in else_if_parts {
            let cond = fmt(m, cond)?;
            else_ifs.push(ElseIf::mk(else_tk, if_tk, cond, then_tk, then_block));
        }
        let else_tk = match else_tk {
            Some(tk) => LOption::some(tk),
            None => LOption::none(),
        };
        let else_body = match else_body {
            Some(body) => LOption::some(body),
            None => LOption::none(),
        };
        Ok(LOption::some(Conditional::mk(
            arg(&stx, 0),
            cond,
            arg(&stx, 2),
            arg(&stx, 3),
            lean_obj::LArray::from_vec(else_ifs),
            else_tk,
            else_body,
        )))
    })
}

/// `fmtUnlessLike`: formats `<unless> <cond> do <seq>`.
pub fn fmt_unless_like(
    m: &mut FmtM<'_>,
    unless_tk: Syntax,
    cond: Syntax,
    do_tk: Syntax,
    seq: Syntax,
) -> R<TaggedDoc> {
    let unless_tk = fmt(m, unless_tk)?;
    let cond = fmt(m, cond)?;
    let lhs = pseudo_app(&[unless_tk, cond]);
    let do_tk = fmt(m, do_tk)?;
    let seq = fmt(m, seq)?;
    Ok(l::keyword_separated(lhs, do_tk, seq, non_flattening()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doUnless",
    decl = "Lean.Fmt.fmtDoUnless",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:335"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoUnless", boxed)]
pub fn fmt_do_unless(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_UNLESS.get()))?;
        fmt_unless_like(m, arg(&stx, 0), arg(&stx, 1), arg(&stx, 2), arg(&stx, 3))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.termUnless",
    decl = "Lean.Fmt.fmtTermUnless",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:341"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermUnless", boxed)]
pub fn fmt_term_unless(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_UNLESS.get()))?;
        fmt_unless_like(m, arg(&stx, 0), arg(&stx, 1), arg(&stx, 2), arg(&stx, 3))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doForDecl",
    decl = "Lean.Fmt.fmtDoForDecl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:347"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoForDecl", boxed)]
pub fn fmt_do_for_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_FOR_DECL.get()))?;
        let (id, colon_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => (Some(arg_of(&g, 0, K_IDENT.get())?), Some(arg(&g, 1))),
            None => (None, None),
        };
        let id = fmt_opt(m, id)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let pat = fmt(m, arg(&stx, 1))?;
        let in_tk = fmt(m, arg(&stx, 2))?;
        let collection = fmt(m, arg(&stx, 3))?;
        let lhs = l::type_ascription(id, colon_tk, pat, l::InfixOperatorFormat::dense());
        Ok(l::infix_operator(
            &[lhs, in_tk, collection],
            l::InfixOperatorFormat::sparse(),
        ))
    })
}

/// `for%$forTk $decls:doForDecl,* do%$doTk $seq:doSeq`, whose arguments 2 and 3 are empty null
/// nodes.
fn for_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    check(matches_null(&arg(stx, 2), 0))?;
    check(matches_null(&arg(stx, 3), 0))?;
    let for_tk = fmt(m, arg(stx, 0))?;
    let decls = fmt_tsep_array(m, &args(&arg(stx, 1)))?;
    let do_tk = fmt(m, arg(stx, 4))?;
    let seq = fmt(m, arg(stx, 5))?;
    let lhs = l::keyword_prefixed_sep_fill(
        for_tk,
        ",",
        decls,
        l::KeywordPrefixedSepFillFormat::NonSticky,
    );
    Ok(l::keyword_separated(lhs, do_tk, seq, non_flattening()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doFor",
    decl = "Lean.Fmt.fmtDoFor",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:359"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoFor", boxed)]
pub fn fmt_do_for(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_FOR.get()))?;
        for_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.termFor",
    decl = "Lean.Fmt.fmtTermFor",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:370"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermFor", boxed)]
pub fn fmt_term_for(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_FOR.get()))?;
        for_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.dependentParam",
    decl = "Lean.Fmt.fmtDependentParam",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:381"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDependentParam", boxed)]
pub fn fmt_dependent_param(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEPENDENT_PARAM.get()))?;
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
    "Lean.Parser.Term.doMatch",
    decl = "Lean.Fmt.fmtDoMatch",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:387"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoMatch", boxed)]
pub fn fmt_do_match(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_MATCH.get()))?;
        let dependent_param = opt_of(&stx, 1, Some(K_DEPENDENT_PARAM.get()))?;
        let generalizing_param = opt_of(&stx, 2, Some(K_GENERALIZING_PARAM.get()))?;
        let motive = opt_of(&stx, 3, Some(K_MOTIVE.get()))?;
        let alts = arg_of(&stx, 6, K_MATCH_ALTS.get())?;
        let match_tk = fmt(m, arg(&stx, 0))?;
        let dependent_param = fmt_opt(m, dependent_param)?;
        let generalizing_param = fmt_opt(m, generalizing_param)?;
        let motive = fmt_opt(m, motive)?;
        let match_lhs = pseudo_app(&[match_tk, dependent_param, generalizing_param, motive]);
        let discrs = fmt_tsep_array(m, &args(&arg(&stx, 4)))?;
        let with_tk = fmt(m, arg(&stx, 5))?;
        let alts = fmt(m, alts)?;
        let r#match = l::keyword_prefixed_sep_fill(
            match_lhs,
            ",",
            discrs,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        );
        Ok(l::keyword_separated(
            r#match,
            with_tk,
            alts,
            non_flattening_unnested(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doMatchExpr",
    decl = "Lean.Fmt.fmtDoMatchExpr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:406"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoMatchExpr", boxed)]
pub fn fmt_do_match_expr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_MATCH_EXPR.get()))?;
        let meta_false = opt_group(&stx, 1, 5)?;
        let alts = arg_of(&stx, 4, K_MATCH_EXPR_ALTS.get())?;
        let match_expr_tk = fmt(m, arg(&stx, 0))?;
        let component = |i: usize| meta_false.as_ref().map(|g| arg(g, i));
        let opt_meta_false = fmt_named_argument_term_q(
            m,
            component(0),
            component(1),
            component(2),
            component(3),
            component(4),
        )?;
        let match_lhs = pseudo_app(&[match_expr_tk, opt_meta_false]);
        let discr = fmt(m, arg(&stx, 2))?;
        let r#match = pseudo_app(&[match_lhs, discr]);
        let with_tk = fmt(m, arg(&stx, 3))?;
        let alts = fmt(m, alts)?;
        Ok(l::keyword_separated(
            r#match,
            with_tk,
            alts,
            non_flattening_unnested(),
        ))
    })
}

/// `fmtTryCatchFinally.Handler`
enum Handler {
    DoCatch {
        lhs_with_arrow: TaggedDoc,
        seq: TaggedDoc,
    },
    DoCatchMatch {
        doc: TaggedDoc,
    },
}

/// `fmtTryCatchFinally`
pub fn fmt_try_catch_finally(
    m: &mut FmtM<'_>,
    stx: Syntax,
    try_tk: Syntax,
    try_seq: Syntax,
    handlers: &[Syntax],
    finally_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let block_count = 1 + handlers.len() + usize::from(finally_q.is_some());
    let has_newline = has_newline(m, &stx);
    let allow_flattening = block_count <= 2 && !has_newline;
    let try_tk = fmt(m, try_tk)?;
    let try_seq = fmt(m, try_seq)?;
    let mut handler_docs = Vec::with_capacity(handlers.len());
    for handler in handlers {
        handler_docs.push(fmt_handler(m, handler)?);
    }
    let (finally_tk, finally_seq) = match finally_q {
        None => (p::empty(), p::empty()),
        Some(r#finally) => {
            check(is_of_kind(&r#finally, K_DO_FINALLY.get()))?;
            let finally_tk = fmt(m, arg(&r#finally, 0))?;
            let finally_seq = fmt(m, arg(&r#finally, 1))?;
            (finally_tk, finally_seq)
        }
    };
    if allow_flattening {
        Ok(p::one_of(&[
            p::flattened(mk(
                &try_tk,
                &try_seq,
                &handler_docs,
                &finally_tk,
                &finally_seq,
                true,
            )),
            mk(
                &try_tk,
                &try_seq,
                &handler_docs,
                &finally_tk,
                &finally_seq,
                false,
            ),
        ]))
    } else {
        Ok(p::unflattenable(mk(
            &try_tk,
            &try_seq,
            &handler_docs,
            &finally_tk,
            &finally_seq,
            false,
        )))
    }
}

/// A `catch` handler of `fmtTryCatchFinally`: `catch%$catchTk $id $[:%$colonTk? $type?:term]?
/// =>%$darrowTk $seq:doSeq` or `catch%$catchTk $alts:matchAlts`.
fn fmt_handler(m: &mut FmtM<'_>, handler: &Syntax) -> R<Handler> {
    if is_of_kind(handler, K_DO_CATCH.get()) {
        let (colon_tk, type_) = match opt_group(handler, 2, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let catch_tk = fmt(m, arg(handler, 0))?;
        let id = fmt(m, arg(handler, 1))?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let darrow_tk = fmt(m, arg(handler, 3))?;
        let seq = fmt(m, arg(handler, 4))?;
        let binding = l::type_ascription(id, colon_tk, type_, l::InfixOperatorFormat::dense());
        let lhs = pseudo_app(&[catch_tk, binding]);
        let lhs_with_arrow = l::spaced_atomic(&[p::hard_nested(lhs), darrow_tk]);
        return Ok(Handler::DoCatch {
            lhs_with_arrow,
            seq,
        });
    }
    check(is_of_kind(handler, K_DO_CATCH_MATCH.get()))?;
    let alts = arg_of(handler, 1, K_MATCH_ALTS.get())?;
    let catch_tk = fmt(m, arg(handler, 0))?;
    let alts = fmt(m, alts)?;
    Ok(Handler::DoCatchMatch {
        doc: l::match_declaration(catch_tk, alts),
    })
}

/// `fmtTryCatchFinally.hasNewline`: whether `stx` spans several lines.
fn has_newline(m: &FmtM<'_>, stx: &Syntax) -> bool {
    use lean_types::init::prelude::{PosRaw, PosRawApi as _};
    use slean_init::core_data::init::prelude::{syntax_get_pos_q, syntax_get_tail_pos_q};
    let byte = |pos: &PosRaw| pos.byte_idx().to_u64().unwrap_or(0) as usize;
    let Some(pos) = syntax_get_pos_q(stx, false).get().map(byte) else {
        return false;
    };
    let Some(tail_pos) = syntax_get_tail_pos_q(stx, false).get().map(byte) else {
        return false;
    };
    get_line_infos(m, pos, tail_pos).len() > 1
}

/// `fmtTryCatchFinally.mk`: the `try`, `catch` and `finally` blocks, one per line.
fn mk(
    try_tk: &TaggedDoc,
    try_seq: &TaggedDoc,
    handlers: &[Handler],
    finally_tk: &TaggedDoc,
    finally_seq: &TaggedDoc,
    allow_flattening: bool,
) -> TaggedDoc {
    let attach = |tk: &TaggedDoc, seq: &TaggedDoc| {
        p::sticky_combine(
            tk.clone(),
            p::nl(),
            p::nested,
            seq.clone(),
            allow_flattening,
        )
    };
    let mut blocks = vec![attach(try_tk, try_seq)];
    blocks.extend(handlers.iter().map(|handler| match handler {
        Handler::DoCatch {
            lhs_with_arrow,
            seq,
        } => attach(lhs_with_arrow, seq),
        Handler::DoCatchMatch { doc } => doc.clone(),
    }));
    blocks.push(attach(finally_tk, finally_seq));
    let n = blocks.len();
    let doc = p::combine(
        blocks
            .into_iter()
            .map(|block| Component::with_sep_after(Some(block), Sep::plain(p::nl())))
            .collect(),
    );
    if n > 1 { p::aligned(doc) } else { doc }
}

/// `try%$tryTk $seq:doSeq $[$handlers]* $[$finally?:doFinally]?`
fn try_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let finally_q = opt_of(stx, 3, Some(K_DO_FINALLY.get()))?;
    fmt_try_catch_finally(
        m,
        stx.clone(),
        arg(stx, 0),
        arg(stx, 1),
        &args(&arg(stx, 2)),
        finally_q,
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doTry",
    decl = "Lean.Fmt.fmtDoTry",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:497"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoTry", boxed)]
pub fn fmt_do_try(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_TRY.get()))?;
        try_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.termTry",
    decl = "Lean.Fmt.fmtTermTry",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:503"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermTry", boxed)]
pub fn fmt_term_try(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_TRY.get()))?;
        try_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doForward",
    decl = "Lean.Fmt.fmtDoForward",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:509"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoForward", boxed)]
pub fn fmt_do_forward(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_FORWARD.get()))?;
        let do_tk = fmt(m, arg(&stx, 0))?;
        let left_arrow_tk = fmt(m, arg(&stx, 1))?;
        let seq = fmt(m, arg(&stx, 2))?;
        let kw = l::atomic(&[do_tk, left_arrow_tk]);
        Ok(l::keyword_prefixed_seq(
            kw,
            seq,
            l::KeywordPrefixedSeqFormat::Sticky,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doWhile",
    decl = "Lean.Fmt.fmtDoWhile",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:519"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoWhile", boxed)]
pub fn fmt_do_while(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_WHILE.get()))?;
        check(matches_null(&arg(&stx, 2), 0))?;
        check(matches_null(&arg(&stx, 3), 0))?;
        let while_tk = fmt(m, arg(&stx, 0))?;
        let cond = fmt(m, arg(&stx, 1))?;
        let lhs = pseudo_app(&[while_tk, cond]);
        let do_tk = fmt(m, arg(&stx, 4))?;
        let seq = fmt(m, arg(&stx, 5))?;
        Ok(l::keyword_separated(lhs, do_tk, seq, non_flattening()))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doRepeatUntil",
    decl = "Lean.Fmt.fmtDoRepeatUntil",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:530"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoRepeatUntil", boxed)]
pub fn fmt_do_repeat_until(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_REPEAT_UNTIL.get()))?;
        check(matches_null(&arg(&stx, 1), 0))?;
        check(matches_null(&arg(&stx, 2), 0))?;
        let repeat_tk = fmt(m, arg(&stx, 0))?;
        let seq = fmt(m, arg(&stx, 3))?;
        let until_tk = fmt(m, arg(&stx, 4))?;
        let cond = fmt(m, arg(&stx, 5))?;
        let until_block = pseudo_app(&[until_tk, cond]);
        let repeat_block = p::nested(l::lines(&[repeat_tk, seq]));
        Ok(l::lines(&[repeat_block, until_block]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doNested",
    decl = "Lean.Fmt.fmtDoNested",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Do.lean:542"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoNested", boxed)]
pub fn fmt_do_nested(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_NESTED.get()))?;
        keyword_prefixed_seq(m, &stx, 1, l::KeywordPrefixedSeqFormat::Sticky)
    })
}
