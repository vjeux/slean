//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Notation.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::basic::{fmt_postfix_operator, fmt_prefix_operator, fmt_with_opt};
use crate::fmt::common_formatters::{
    fmt_app_like, fmt_named_argument_term, fmt_named_argument_term_q,
};
use crate::fmt::formatters::lean::parser::term::{
    deconstruct_pipe_proj, fmt_doc_comment_with, fmt_pipe_proj_like,
};
use crate::fmt::formatters::prelude::*;
use lean_obj::LArray;
use lean_types::OptionApi as _;
use lean_types::init::prelude::SyntaxView;
use lean_types::lean::fmt::fmt_m::attribute::{Conditional, ConditionalApi as _};
use lean_types::lean::fmt::formatters::init::notation::EndsInIdent;

crate::static_name! {
    K_PREC_PAREN = "prec(_)";
    K_PRIO_PAREN = "prio(_)";
    K_STX_NOT_FOLLOWED_BY = "stx!_";
    K_TERM_NEG = "term-_";
    K_TERM_INV = "term_⁻¹";
    K_TERM_PIPE_LEFT = "term_<|_";
    K_TERM_PIPE_RIGHT = "term_|>_";
    K_TERM_DOLLAR = "term_$__";
    K_RAW_NAT_LIT = "rawNatLit";
    K_BINDER_IDENT = "Lean.binderIdent";
    K_CASE_ARG = "Lean.Parser.Tactic.caseArg";
    K_IF_THEN_ELSE = "termIfThenElse";
    K_DEP_IF_THEN_ELSE = "termDepIfThenElse";
    K_IF_LET = "termIfLet";
    K_BOOL_IF_THEN_ELSE = "boolIfThenElse";
    K_SUBTYPE = "term{_:_//_}";
    K_WITHOUT_EXPECTED_TYPE = "termWithout_expected_type_";
    K_MOD_CAST = "Lean.modCast";
    K_INCLUDE_STR = "Lean.includeStr";
    K_WITH_ANNOTATE_TERM = "Lean.withAnnotateTerm";
    K_BY_ELAB = "Lean.byElab";
    K_DEPRECATED = "Lean.deprecated";
    K_DEPRECATED_TYPE_CHANGED = "Lean.deprecatedTypeChanged";
    K_DEPRECATED_ARG = "Lean.deprecated_arg";
    K_SUGGEST_FOR = "Lean.suggest_for";
    K_UNIV_OUT_PARAMS = "Lean.univ_out_params";
    K_COMMAND_CODE_ACTION = "Lean.command_code_action";
    K_BUILTIN_COMMAND_CODE_ACTION = "Lean.builtin_command_code_action";
    K_RUN_CMD = "Lean.runCmd";
    K_RUN_ELAB = "Lean.runElab";
    K_RUN_META = "Lean.runMeta";
    K_REDUCE_CONFIG = "Lean.reduceConfig";
    K_REDUCE_CMD = "Lean.reduceCmd";
    K_SET_LIBRARY_SUGGESTIONS = "Lean.setLibrarySuggestionsCmd";
    K_DISCR_TREE_KEY_CMD = "Lean.Parser.discrTreeKeyCmd";
    K_DISCR_TREE_SIMP_KEY_CMD = "Lean.Parser.discrTreeSimpKeyCmd";
    K_SEAL = "Lean.Parser.commandSeal__";
    K_UNSEAL = "Lean.Parser.commandUnseal__";
    K_TIME_CMD = "Lean.Parser.timeCmd";
    K_CHECK_TACTIC = "Lean.Parser.checkTactic";
    K_CHECK_TACTIC_FAILURE = "Lean.Parser.checkTacticFailure";
    K_CHECK_SIMP = "Lean.Parser.checkSimp";
    K_CHECK_SIMP_FAILURE = "Lean.Parser.checkSimpFailure";
    K_GUARD_MSGS_FILTER = "Lean.guardMsgsFilter";
    K_GUARD_MSGS_FILTER_ACTION = "Lean.guardMsgsFilterAction";
    K_GUARD_MSGS_FILTER_SEVERITY = "Lean.guardMsgsFilterSeverity";
    K_GUARD_MSGS_WHITESPACE = "Lean.guardMsgsWhitespace";
    K_GUARD_MSGS_WHITESPACE_ARG = "Lean.guardMsgsWhitespaceArg";
    K_GUARD_MSGS_ORDERING = "Lean.guardMsgsOrdering";
    K_GUARD_MSGS_ORDERING_ARG = "Lean.guardMsgsOrderingArg";
    K_GUARD_MSGS_POSITIONS = "Lean.guardMsgsPositions";
    K_GUARD_MSGS_POSITIONS_ARG = "Lean.guardMsgsPositionsArg";
    K_GUARD_MSGS_SUBSTRING = "Lean.guardMsgsSubstring";
    K_GUARD_MSGS_SPEC = "Lean.guardMsgsSpec";
    K_GUARD_MSGS_CMD = "Lean.guardMsgsCmd";
    K_GUARD_PANIC_CMD = "Lean.guardPanicCmd";
    K_INFO_TREES_CMD = "Lean.infoTreesCmd";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_HOLE = "Lean.Parser.Term.hole";
    K_CHOICE = "choice";
    K_IDENT = "ident";
    K_NUM = "num";
    K_STR = "str";
    K_GROUP = "group";
    N_FMT_DOC_COMMENT = "Lean.Fmt.fmtDocComment";
}

/// `Layouts.pseudoApplication terms` (the default format).
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `kw%$tk $ids:ident*`: the keyword applied to the identifiers.
fn keyword_applied_to_args(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let ids = fmt_array(m, &args(&arg(stx, 1)))?;
    let mut terms = vec![tk];
    terms.extend(ids);
    Ok(pseudo_app(&terms))
}

/// `kw%$tk $t:term`: the keyword applied to the term.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, t]))
}

/// `(%$lbTk $x )%$rbTk`: the parenthesized argument.
fn parenthesized(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let lb_tk = fmt(m, arg(stx, 0))?;
    let x = fmt(m, arg(stx, 1))?;
    let rb_tk = fmt(m, arg(stx, 2))?;
    Ok(l::parens(lb_tk, x, rb_tk))
}

#[lean_obj::builtin_fmt(
    "prec(_)",
    decl = "Lean.Fmt.fmtPrecParen",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrecParen", boxed)]
pub fn fmt_prec_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PREC_PAREN.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Syntax.addPrec",
    decl = "Lean.Fmt.fmtAddPrec",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAddPrec", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_add_prec() -> InfixOperation {
    infix_operation(false, Some((65, 0, 66)))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Syntax.subPrec",
    decl = "Lean.Fmt.fmtSubPrec",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSubPrec", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_sub_prec() -> InfixOperation {
    infix_operation(false, Some((65, 0, 66)))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Syntax.addPrio",
    decl = "Lean.Fmt.fmtAddPrio",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:40"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAddPrio", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_add_prio() -> InfixOperation {
    infix_operation(false, Some((65, 0, 66)))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Syntax.subPrio",
    decl = "Lean.Fmt.fmtSubPrio",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:46"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSubPrio", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_sub_prio() -> InfixOperation {
    infix_operation(false, Some((65, 0, 66)))
}

#[lean_obj::builtin_fmt(
    "prio(_)",
    decl = "Lean.Fmt.fmtPrioParen",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:52"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrioParen", boxed)]
pub fn fmt_prio_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRIO_PAREN.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "stx_+",
    decl = "Lean.Fmt.fmtStxPostfix",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:62"
)]
#[lean_obj::builtin_fmt(
    "stx_*",
    decl = "Lean.Fmt.fmtStxPostfix",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:62",
    ordinal = "1"
)]
#[lean_obj::builtin_fmt(
    "stx_,*",
    decl = "Lean.Fmt.fmtStxPostfix",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:62",
    ordinal = "2"
)]
#[lean_obj::builtin_fmt(
    "stx_,+",
    decl = "Lean.Fmt.fmtStxPostfix",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:62",
    ordinal = "3"
)]
#[lean_obj::builtin_fmt(
    "stx_,*,?",
    decl = "Lean.Fmt.fmtStxPostfix",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:62",
    ordinal = "4"
)]
#[lean_obj::builtin_fmt(
    "stx_,+,?",
    decl = "Lean.Fmt.fmtStxPostfix",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:62",
    ordinal = "5"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStxPostfix", boxed)]
pub fn fmt_stx_postfix(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_postfix_operator(m, stx.clone()))
}

/// `prio` of the `Max EndsInIdent` instance.
fn ends_in_ident_prio(e: &EndsInIdent) -> u8 {
    match e {
        EndsInIdent::Empty => 0,
        EndsInIdent::EndsInNonIdent => 2,
        EndsInIdent::EndsInIdent => 1,
    }
}

/// `max` of the `Max EndsInIdent` instance: the operand of the higher `prio`, the first on a tie.
fn max_ends_in_ident(a: EndsInIdent, b: EndsInIdent) -> EndsInIdent {
    if ends_in_ident_prio(&a) >= ends_in_ident_prio(&b) {
        a
    } else {
        b
    }
}

#[lean_obj::builtin_fmt(
    "stx_?",
    decl = "Lean.Fmt.fmtStxOptional",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:83"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStxOptional", boxed)]
pub fn fmt_stx_optional(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(args(stx).len() == 2)?;
        let operand = p::get_stx_arg_bang(stx, 0)?;
        let question_tk = p::get_stx_arg_bang(stx, 1)?;
        let ends_in_id = ends_in_ident(&operand);
        let operand = fmt(m, operand)?;
        let question_tk = fmt(m, question_tk)?;
        let format = if matches!(ends_in_id, EndsInIdent::EndsInIdent) {
            l::PostfixOperatorFormat::WithSpacing
        } else {
            l::PostfixOperatorFormat::WithoutSpacing
        };
        Ok(l::postfix_operator(operand, question_tk, format))
    })
}

/// `fmtStxOptional.endsInIdent`: whether the syntax ends in an identifier, a choice node by the
/// highest `prio` among its alternatives.
fn ends_in_ident(stx: &Syntax) -> EndsInIdent {
    match stx.view() {
        SyntaxView::Missing => EndsInIdent::Empty,
        SyntaxView::Atom { .. } => EndsInIdent::EndsInNonIdent,
        SyntaxView::Ident { .. } => EndsInIdent::EndsInIdent,
        SyntaxView::Node { kind, args, .. } => {
            if args.is_empty() {
                EndsInIdent::Empty
            } else if kind == K_CHOICE.get() {
                args.iter()
                    .map(ends_in_ident)
                    .reduce(max_ends_in_ident)
                    .unwrap_or(EndsInIdent::Empty)
            } else {
                args.iter()
                    .map(ends_in_ident)
                    .filter(|e| !matches!(e, EndsInIdent::Empty))
                    .last()
                    .unwrap_or(EndsInIdent::Empty)
            }
        }
    }
}

#[lean_obj::builtin_fmt(
    "stx!_",
    decl = "Lean.Fmt.fmtStxNotFollowedBy",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:107"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStxNotFollowedBy", boxed)]
pub fn fmt_stx_not_followed_by(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STX_NOT_FOLLOWED_BY.get()))?;
        let not_tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            not_tk,
            s,
            l::PrefixOperatorFormat::WithoutSpacingIfAtomic,
        ))
    })
}

#[lean_obj::builtin_infix_fmt(
    "stx_<|>_",
    decl = "Lean.Fmt.fmtStxOrelse",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:115"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStxOrelse", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_stx_orelse() -> InfixOperation {
    infix_operation(false, Some((2, 2, 1)))
}

#[lean_obj::builtin_fmt(
    "term¬_",
    decl = "Lean.Fmt.fmtTermNot",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:121"
)]
#[lean_obj::builtin_fmt(
    "term!_",
    decl = "Lean.Fmt.fmtTermNot",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:121",
    ordinal = "1"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermNot", boxed)]
pub fn fmt_term_not(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_prefix_operator(m, stx.clone()))
}

#[lean_obj::builtin_fmt(
    "term-_",
    decl = "Lean.Fmt.fmtTermNeg",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:124"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermNeg", boxed)]
pub fn fmt_term_neg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_NEG.get()))?;
        let operand = arg(&stx, 1);
        let format = if is_of_kind(&operand, K_NUM.get()) {
            l::PrefixOperatorFormat::WithoutSpacing
        } else {
            l::PrefixOperatorFormat::WithoutSpacingIfAtomic
        };
        let neg_tk = fmt(m, arg(&stx, 0))?;
        let operand = fmt(m, operand)?;
        Ok(l::prefix_operator(neg_tk, operand, format))
    })
}

#[lean_obj::builtin_fmt(
    "term_⁻¹",
    decl = "Lean.Fmt.fmtTermInv",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:136"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermInv", boxed)]
pub fn fmt_term_inv(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_INV.get()))?;
        let t = fmt(m, arg(&stx, 0))?;
        let inv_tk = fmt(m, arg(&stx, 1))?;
        Ok(p::mk_self_delimited(
            l::postfix_operator(t, inv_tk, l::PostfixOperatorFormat::WithoutSpacing),
            false,
        ))
    })
}

#[lean_obj::builtin_infix_fmt(
    "term_∈_",
    decl = "Lean.Fmt.fmtTermMem",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:144"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermMem", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_term_mem() -> InfixOperation {
    infix_operation(false, Some((50, 50, 50)))
}

#[lean_obj::builtin_infix_fmt(
    "term_∉_",
    decl = "Lean.Fmt.fmtTermNotMem",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:150"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermNotMem", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_term_not_mem() -> InfixOperation {
    infix_operation(false, Some((50, 50, 50)))
}

#[lean_obj::builtin_infix_fmt(
    "term_≤_",
    decl = "Lean.Fmt.fmtTermLe",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:156"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermLe", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_term_le() -> InfixOperation {
    infix_operation(true, Some((50, 51, 51)))
}

#[lean_obj::builtin_infix_fmt(
    "term_≥_",
    decl = "Lean.Fmt.fmtTermGe",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:162"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermGe", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_term_ge() -> InfixOperation {
    infix_operation(true, Some((50, 51, 51)))
}

#[lean_obj::builtin_infix_fmt(
    "term_∧_",
    decl = "Lean.Fmt.fmtTermAnd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:168"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermAnd", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_term_and() -> InfixOperation {
    infix_operation(false, Some((35, 36, 35)))
}

#[lean_obj::builtin_infix_fmt(
    "term_∨_",
    decl = "Lean.Fmt.fmtTermOr",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:174"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermOr", module = "Lean.Fmt.Formatters.Init.Notation")]
pub fn fmt_term_or() -> InfixOperation {
    infix_operation(false, Some((30, 31, 30)))
}

/// `Lean.Fmt.PipeOperator`: one link of a pipe chain.
pub struct PipeOperator {
    pub lhs: Syntax,
    pub pipe_tk: Syntax,
    pub rhs: Syntax,
}

/// `fmtPipeOperator`: the chain of pipes `deconstruct_q` takes apart, as a pipe operator.
pub fn fmt_pipe_operator(
    m: &mut FmtM<'_>,
    deconstruct_q: &dyn Fn(&Syntax) -> Option<PipeOperator>,
    stx: Syntax,
) -> R<TaggedDoc> {
    let mut stx = stx;
    let mut chain = Vec::new();
    while let Some(pipe_op) = deconstruct_q(&stx) {
        chain.push(fmt(m, pipe_op.lhs)?);
        chain.push(fmt(m, pipe_op.pipe_tk)?);
        stx = pipe_op.rhs;
    }
    check(!chain.is_empty())?;
    chain.push(fmt(m, stx)?);
    Ok(l::pipe_operator(&chain))
}

/// `$lhs:term <pipe>%$pipeTk $rhs:term` of kind `kind`: its parts.
fn deconstruct_pipe(stx: &Syntax, kind: &Name) -> Option<PipeOperator> {
    is_of_kind(stx, kind).then(|| PipeOperator {
        lhs: arg(stx, 0),
        pipe_tk: arg(stx, 1),
        rhs: arg(stx, 2),
    })
}

#[lean_obj::builtin_fmt(
    "term_<|_",
    decl = "Lean.Fmt.fmtTermPipeLeft",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:199"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermPipeLeft", boxed)]
pub fn fmt_term_pipe_left(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        fmt_pipe_operator(m, &|stx| deconstruct_pipe(stx, K_TERM_PIPE_LEFT.get()), stx)
    })
}

/// `fmtTermPipeRight`'s deconstruction: `$lhs:term |>%$pipeTk $rhs:term`, else a pipe projection.
fn deconstruct_pipe_right(m: &mut FmtM<'_>, stx: Syntax) -> R<Option<(Syntax, TaggedDoc)>> {
    if !is_of_kind(&stx, K_TERM_PIPE_RIGHT.get()) {
        return deconstruct_pipe_proj(m, stx);
    }
    let pipe_tk = fmt(m, arg(&stx, 1))?;
    let rhs = fmt(m, arg(&stx, 2))?;
    let pipe = l::prefix_operator(pipe_tk, rhs, l::PrefixOperatorFormat::WithSpacing);
    Ok(Some((arg(&stx, 0), pipe)))
}

#[lean_obj::builtin_fmt(
    "term_|>_",
    decl = "Lean.Fmt.fmtTermPipeRight",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:205"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermPipeRight", boxed)]
pub fn fmt_term_pipe_right(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        fmt_pipe_proj_like(m, stx, &deconstruct_pipe_right)
    })
}

#[lean_obj::builtin_fmt(
    "term_$__",
    decl = "Lean.Fmt.fmtTermDollar",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:215"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermDollar", boxed)]
pub fn fmt_term_dollar(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        fmt_pipe_operator(m, &|stx| deconstruct_pipe(stx, K_TERM_DOLLAR.get()), stx)
    })
}

#[lean_obj::builtin_fmt(
    "rawNatLit",
    decl = "Lean.Fmt.fmtRawNatLit",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:221"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRawNatLit", boxed)]
pub fn fmt_raw_nat_lit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RAW_NAT_LIT.get()))?;
        let n = arg_of(&stx, 1, K_NUM.get())?;
        fmt_app_like(m, &[arg(&stx, 0), n])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.binderIdent",
    decl = "Lean.Fmt.fmtBinderIdent",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:226"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderIdent", boxed)]
pub fn fmt_binder_ident(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BINDER_IDENT.get()))?;
        let b = arg(&stx, 0);
        // `_` is a `hole` node, whose atom is the token.
        if is_of_kind(&b, K_HOLE.get()) {
            return fmt(m, arg(&b, 0));
        }
        check(is_of_kind(&b, K_IDENT.get()))?;
        fmt(m, b)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.caseArg",
    decl = "Lean.Fmt.fmtCaseArg",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:232"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCaseArg", boxed)]
pub fn fmt_case_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASE_ARG.get()))?;
        let tag = arg_of(&stx, 0, K_BINDER_IDENT.get())?;
        let tag = fmt(m, tag)?;
        let ids = fmt_array(m, &args(&arg(&stx, 1)))?;
        let mut terms = vec![tag];
        terms.extend(ids);
        Ok(pseudo_app(&terms))
    })
}

/// `some { ifTk, cond, thenTk, thenBody, elseTk? := elseTk, elseBody? := elseBody }`.
fn conditional(
    if_tk: Syntax,
    cond: TaggedDoc,
    then_tk: Syntax,
    then_body: Syntax,
    else_tk: Syntax,
    else_body: Syntax,
) -> lean_types::Option<Conditional> {
    lean_types::Option::some(Conditional::mk(
        if_tk,
        cond,
        then_tk,
        then_body,
        LArray::new(),
        lean_types::Option::some(else_tk),
        lean_types::Option::some(else_body),
    ))
}

#[lean_obj::builtin_conditional_fmt(
    "termIfThenElse",
    decl = "Lean.Fmt.fmtIfThenElse",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:240"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIfThenElse", boxed)]
pub fn fmt_if_then_else(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| -> R<lean_types::Option<Conditional>> {
        if !is_of_kind(&stx, K_IF_THEN_ELSE.get()) {
            return Ok(lean_types::Option::none());
        }
        let cond = fmt(m, arg(&stx, 1))?;
        Ok(conditional(
            arg(&stx, 0),
            cond,
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
            arg(&stx, 5),
        ))
    })
}

#[lean_obj::builtin_conditional_fmt(
    "termDepIfThenElse",
    decl = "Lean.Fmt.fmtDepIfThenElse",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:248"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDepIfThenElse", boxed)]
pub fn fmt_dep_if_then_else(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| -> R<lean_types::Option<Conditional>> {
        if !is_of_kind(&stx, K_DEP_IF_THEN_ELSE.get())
            || !is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get())
        {
            return Ok(lean_types::Option::none());
        }
        let h = fmt(m, arg(&stx, 1))?;
        let colon_tk = fmt(m, arg(&stx, 2))?;
        let c = fmt(m, arg(&stx, 3))?;
        let cond = l::type_ascription(h, colon_tk, c, l::InfixOperatorFormat::dense());
        Ok(conditional(
            arg(&stx, 0),
            cond,
            arg(&stx, 4),
            arg(&stx, 5),
            arg(&stx, 6),
            arg(&stx, 7),
        ))
    })
}

#[lean_obj::builtin_conditional_fmt(
    "termIfLet",
    decl = "Lean.Fmt.fmtIfLet",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:260"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIfLet", boxed)]
pub fn fmt_if_let(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| -> R<lean_types::Option<Conditional>> {
        if !is_of_kind(&stx, K_IF_LET.get()) {
            return Ok(lean_types::Option::none());
        }
        let let_tk = fmt(m, arg(&stx, 1))?;
        let pat = fmt(m, arg(&stx, 2))?;
        let colon_eq_tk = fmt(m, arg(&stx, 3))?;
        let d = fmt(m, arg(&stx, 4))?;
        let assignment = l::assignment_declaration(pat, colon_eq_tk, d, false);
        let cond = p::combine(vec![
            p::Component::with_sep_after(Some(let_tk), p::Sep::plain(p::space())),
            p::Component::some(assignment),
        ]);
        Ok(conditional(
            arg(&stx, 0),
            cond,
            arg(&stx, 5),
            arg(&stx, 6),
            arg(&stx, 7),
            arg(&stx, 8),
        ))
    })
}

#[lean_obj::builtin_conditional_fmt(
    "boolIfThenElse",
    decl = "Lean.Fmt.fmtBoolIfThenElse",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:274"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBoolIfThenElse", boxed)]
pub fn fmt_bool_if_then_else(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| -> R<lean_types::Option<Conditional>> {
        if !is_of_kind(&stx, K_BOOL_IF_THEN_ELSE.get()) {
            return Ok(lean_types::Option::none());
        }
        let cond = fmt(m, arg(&stx, 1))?;
        Ok(conditional(
            arg(&stx, 0),
            cond,
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
            arg(&stx, 5),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "term{_:_//_}",
    decl = "Lean.Fmt.fmtSubtype",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:282"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSubtype", boxed)]
pub fn fmt_subtype(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SUBTYPE.get()))?;
        let x = arg_of(&stx, 1, K_IDENT.get())?;
        let (colon_tk, type_) = match opt_group(&stx, 2, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let x = fmt(m, x)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let slash_tk = fmt(m, arg(&stx, 3))?;
        let prop = fmt(m, arg(&stx, 4))?;
        let rb_tk = fmt(m, arg(&stx, 5))?;
        let lhs = l::type_ascription(x, colon_tk, type_, l::InfixOperatorFormat::dense());
        Ok(l::subtype(
            lb_tk,
            lhs,
            slash_tk,
            prop,
            rb_tk,
            l::BracketFormat::dense(),
        ))
    })
}

/// `kw%$tk $x:term`, after its kind check: `fmtAppLike #[tk, x]`.
fn app_like_keyword(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    fmt_app_like(m, &[arg(stx, 0), arg(stx, 1)])
}

#[lean_obj::builtin_fmt(
    "termWithout_expected_type_",
    decl = "Lean.Fmt.fmtWithoutExpectedType",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:297"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithoutExpectedType", boxed)]
pub fn fmt_without_expected_type(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITHOUT_EXPECTED_TYPE.get()))?;
        app_like_keyword(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.modCast",
    decl = "Lean.Fmt.fmtModCast",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:302"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtModCast", boxed)]
pub fn fmt_mod_cast(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MOD_CAST.get()))?;
        app_like_keyword(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.includeStr",
    decl = "Lean.Fmt.fmtIncludeStr",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:307"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIncludeStr", boxed)]
pub fn fmt_include_str(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INCLUDE_STR.get()))?;
        app_like_keyword(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.withAnnotateTerm",
    decl = "Lean.Fmt.fmtWithAnnotateTerm",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:312"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithAnnotateTerm", boxed)]
pub fn fmt_with_annotate_term(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_ANNOTATE_TERM.get()))?;
        fmt_app_like(m, &[arg(&stx, 0), arg(&stx, 1), arg(&stx, 2)])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.byElab",
    decl = "Lean.Fmt.fmtByElab",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:318"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtByElab", boxed)]
pub fn fmt_by_elab(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BY_ELAB.get()))?;
        fmt_run_do_seq_cmd(m, arg(&stx, 0), arg(&stx, 1))
    })
}

/// `$[ (%$lbTk? since%$sinceTk? :=%$colonEqTk? $since?:str )%$rbTk?]?` at argument `i`: its parts.
fn since_param(stx: &Syntax, i: usize) -> R<[Option<Syntax>; 5]> {
    Ok(match opt_group(stx, i, 5)? {
        Some(g) => {
            let since = arg_of(&g, 3, K_STR.get())?;
            [
                Some(arg(&g, 0)),
                Some(arg(&g, 1)),
                Some(arg(&g, 2)),
                Some(since),
                Some(arg(&g, 4)),
            ]
        }
        None => [None, None, None, None, None],
    })
}

/// `fmtNamedArgumentTerm?` of a `(since := "…")` parameter.
fn fmt_since_param(m: &mut FmtM<'_>, since: [Option<Syntax>; 5]) -> R<TaggedDoc> {
    let [lb_tk, since_tk, colon_eq_tk, since, rb_tk] = since;
    fmt_named_argument_term_q(m, lb_tk, since_tk, colon_eq_tk, since, rb_tk)
}

#[lean_obj::builtin_fmt(
    "Lean.deprecated",
    decl = "Lean.Fmt.fmtDeprecated",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:328"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeprecated", boxed)]
pub fn fmt_deprecated(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEPRECATED.get()))?;
        let id = opt_of(&stx, 1, Some(K_IDENT.get()))?;
        let msg = opt_of(&stx, 2, Some(K_STR.get()))?;
        let type_changed = opt_of(&stx, 3, Some(K_DEPRECATED_TYPE_CHANGED.get()))?;
        let since = since_param(&stx, 4)?;
        let tk = fmt(m, arg(&stx, 0))?;
        let id = fmt_opt(m, id)?;
        let msg = fmt_opt(m, msg)?;
        let type_changed = fmt_opt(m, type_changed)?;
        let since_param = fmt_since_param(m, since)?;
        Ok(pseudo_app(&[tk, id, msg, type_changed, since_param]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.deprecated_arg",
    decl = "Lean.Fmt.fmtDeprecatedArg",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:341"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeprecatedArg", boxed)]
pub fn fmt_deprecated_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEPRECATED_ARG.get()))?;
        let old = arg_of(&stx, 1, K_IDENT.get())?;
        let new = opt_of(&stx, 2, Some(K_IDENT.get()))?;
        let msg = opt_of(&stx, 3, Some(K_STR.get()))?;
        let since = since_param(&stx, 4)?;
        let tk = fmt(m, arg(&stx, 0))?;
        let old = fmt(m, old)?;
        let new = fmt_opt(m, new)?;
        let msg = fmt_opt(m, msg)?;
        let since_param = fmt_since_param(m, since)?;
        Ok(pseudo_app(&[tk, old, new, msg, since_param]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.suggest_for",
    decl = "Lean.Fmt.fmtSuggestFor",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:353"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSuggestFor", boxed)]
pub fn fmt_suggest_for(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SUGGEST_FOR.get()))?;
        keyword_applied_to_args(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.univ_out_params",
    decl = "Lean.Fmt.fmtUnivOutParams",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:361"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnivOutParams", boxed)]
pub fn fmt_univ_out_params(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNIV_OUT_PARAMS.get()))?;
        keyword_applied_to_args(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.command_code_action",
    decl = "Lean.Fmt.fmtCommandCodeAction",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:369"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCommandCodeAction", boxed)]
pub fn fmt_command_code_action(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_COMMAND_CODE_ACTION.get()))?;
        keyword_applied_to_args(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.builtin_command_code_action",
    decl = "Lean.Fmt.fmtBuiltinCommandCodeAction",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:377"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinCommandCodeAction", boxed)]
pub fn fmt_builtin_command_code_action(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BUILTIN_COMMAND_CODE_ACTION.get()))?;
        keyword_applied_to_args(m, &stx)
    })
}

/// `fmtRunDoSeqCmd`: the keyword followed by its `do` sequence.
pub fn fmt_run_do_seq_cmd(m: &mut FmtM<'_>, tk: Syntax, do_seq: Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let do_seq = fmt(m, do_seq)?;
    Ok(l::keyword_prefixed_seq(
        tk,
        do_seq,
        l::KeywordPrefixedSeqFormat::NonSticky,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.runCmd",
    decl = "Lean.Fmt.fmtRunCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:392"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRunCmd", boxed)]
pub fn fmt_run_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RUN_CMD.get()))?;
        fmt_run_do_seq_cmd(m, arg(&stx, 0), arg(&stx, 1))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.runElab",
    decl = "Lean.Fmt.fmtRunElab",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:397"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRunElab", boxed)]
pub fn fmt_run_elab(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RUN_ELAB.get()))?;
        fmt_run_do_seq_cmd(m, arg(&stx, 0), arg(&stx, 1))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.runMeta",
    decl = "Lean.Fmt.fmtRunMeta",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:402"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRunMeta", boxed)]
pub fn fmt_run_meta(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RUN_META.get()))?;
        fmt_run_do_seq_cmd(m, arg(&stx, 0), arg(&stx, 1))
    })
}

/// `fmtReduceConfig`: each `(id := t)` of the configuration.
pub fn fmt_reduce_config(m: &mut FmtM<'_>, c: Syntax) -> R<Vec<TaggedDoc>> {
    check(is_of_kind(&c, K_REDUCE_CONFIG.get()))?;
    let mut items = Vec::new();
    for g in args(&arg(&c, 0)) {
        check(is_of_kind(&g, K_GROUP.get()))?;
        let id = arg_of(&g, 1, K_IDENT.get())?;
        items.push((arg(&g, 0), id, arg(&g, 2), arg(&g, 3), arg(&g, 4)));
    }
    let mut out = Vec::new();
    for (lb_tk, id, colon_eq_tk, t, rb_tk) in items {
        out.push(fmt_named_argument_term(
            m,
            lb_tk,
            id,
            colon_eq_tk,
            t,
            rb_tk,
        )?);
    }
    Ok(out)
}

#[lean_obj::builtin_fmt(
    "Lean.reduceCmd",
    decl = "Lean.Fmt.fmtReduceCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:416"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtReduceCmd", boxed)]
pub fn fmt_reduce_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REDUCE_CMD.get()))?;
        let config = arg_of(&stx, 1, K_REDUCE_CONFIG.get())?;
        let tk = fmt(m, arg(&stx, 0))?;
        let config = fmt_reduce_config(m, config)?;
        let mut terms = vec![tk];
        terms.extend(config);
        let reduce = pseudo_app(&terms);
        let e = fmt(m, arg(&stx, 2))?;
        Ok(pseudo_app(&[reduce, e]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.setLibrarySuggestionsCmd",
    decl = "Lean.Fmt.fmtSetLibrarySuggestions",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:426"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSetLibrarySuggestions", boxed)]
pub fn fmt_set_library_suggestions(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SET_LIBRARY_SUGGESTIONS.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.discrTreeKeyCmd",
    decl = "Lean.Fmt.fmtDiscrTreeKeyCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:434"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDiscrTreeKeyCmd", boxed)]
pub fn fmt_discr_tree_key_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DISCR_TREE_KEY_CMD.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.discrTreeSimpKeyCmd",
    decl = "Lean.Fmt.fmtDiscrTreeSimpKeyCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:442"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDiscrTreeSimpKeyCmd", boxed)]
pub fn fmt_discr_tree_simp_key_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DISCR_TREE_SIMP_KEY_CMD.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.commandSeal__",
    decl = "Lean.Fmt.fmtSeal",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:450"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSeal", boxed)]
pub fn fmt_seal(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SEAL.get()))?;
        keyword_applied_to_args(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.commandUnseal__",
    decl = "Lean.Fmt.fmtUnseal",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:458"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnseal", boxed)]
pub fn fmt_unseal(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNSEAL.get()))?;
        keyword_applied_to_args(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.timeCmd",
    decl = "Lean.Fmt.fmtTimeCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:466"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTimeCmd", boxed)]
pub fn fmt_time_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TIME_CMD.get()))?;
        let tk = fmt(m, arg(&stx, 0))?;
        let cmd = fmt(m, arg(&stx, 1))?;
        Ok(l::spaced_atomic(&[tk, cmd]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.checkTactic",
    decl = "Lean.Fmt.fmtCheckTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:474"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCheckTactic", boxed)]
pub fn fmt_check_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK_TACTIC.get()))?;
        let tk = fmt(m, arg(&stx, 0))?;
        let lhs = fmt(m, arg(&stx, 1))?;
        let arrow_tk = fmt(m, arg(&stx, 2))?;
        let rhs = fmt(m, arg(&stx, 3))?;
        let by_tk = fmt(m, arg(&stx, 4))?;
        let tac = fmt(m, arg(&stx, 5))?;
        let rel = l::infix_operator(&[lhs, arrow_tk, rhs], l::InfixOperatorFormat::sparse());
        let head = pseudo_app(&[tk, rel]);
        Ok(l::keyword_separated(
            head,
            by_tk,
            tac,
            l::KeywordSeparatedFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.checkTacticFailure",
    decl = "Lean.Fmt.fmtCheckTacticFailure",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:489"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCheckTacticFailure", boxed)]
pub fn fmt_check_tactic_failure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK_TACTIC_FAILURE.get()))?;
        let head = keyword_applied(m, &stx)?;
        let by_tk = fmt(m, arg(&stx, 2))?;
        let tac = fmt(m, arg(&stx, 3))?;
        Ok(l::keyword_separated(
            head,
            by_tk,
            tac,
            l::KeywordSeparatedFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.checkSimp",
    decl = "Lean.Fmt.fmtCheckSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:500"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCheckSimp", boxed)]
pub fn fmt_check_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK_SIMP.get()))?;
        let tk = fmt(m, arg(&stx, 0))?;
        let lhs = fmt(m, arg(&stx, 1))?;
        let arrow_tk = fmt(m, arg(&stx, 2))?;
        let rhs = fmt(m, arg(&stx, 3))?;
        let rel = l::infix_operator(&[lhs, arrow_tk, rhs], l::InfixOperatorFormat::sparse());
        Ok(pseudo_app(&[tk, rel]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.checkSimpFailure",
    decl = "Lean.Fmt.fmtCheckSimpFailure",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:511"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCheckSimpFailure", boxed)]
pub fn fmt_check_simp_failure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK_SIMP_FAILURE.get()))?;
        let tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        let fail_tk = fmt(m, arg(&stx, 2))?;
        let post = l::postfix_operator(t, fail_tk, l::PostfixOperatorFormat::WithSpacing);
        Ok(pseudo_app(&[tk, post]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsFilter",
    decl = "Lean.Fmt.fmtGuardMsgsFilter",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:521"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsFilter", boxed)]
pub fn fmt_guard_msgs_filter(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_MSGS_FILTER.get()))?;
        let action = opt_of(&stx, 0, Some(K_GUARD_MSGS_FILTER_ACTION.get()))?;
        let severity = arg_of(&stx, 1, K_GUARD_MSGS_FILTER_SEVERITY.get())?;
        let action = fmt_opt(m, action)?;
        let severity = fmt(m, severity)?;
        Ok(pseudo_app(&[action, severity]))
    })
}

/// `kw%$tk :=%$colonEqTk $arg`, after its checks: the keyword assigned the argument.
fn keyword_assignment(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let colon_eq_tk = fmt(m, arg(stx, 1))?;
    let arg_ = fmt(m, arg(stx, 2))?;
    Ok(l::assignment_declaration(tk, colon_eq_tk, arg_, false))
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsWhitespace",
    decl = "Lean.Fmt.fmtGuardMsgsWhitespace",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:530"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsWhitespace", boxed)]
pub fn fmt_guard_msgs_whitespace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_MSGS_WHITESPACE.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_GUARD_MSGS_WHITESPACE_ARG.get()))?;
        keyword_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsOrdering",
    decl = "Lean.Fmt.fmtGuardMsgsOrdering",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:539"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsOrdering", boxed)]
pub fn fmt_guard_msgs_ordering(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_MSGS_ORDERING.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_GUARD_MSGS_ORDERING_ARG.get()))?;
        keyword_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsPositions",
    decl = "Lean.Fmt.fmtGuardMsgsPositions",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:548"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsPositions", boxed)]
pub fn fmt_guard_msgs_positions(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_MSGS_POSITIONS.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_GUARD_MSGS_POSITIONS_ARG.get()))?;
        keyword_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsSubstring",
    decl = "Lean.Fmt.fmtGuardMsgsSubstring",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:557"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsSubstring", boxed)]
pub fn fmt_guard_msgs_substring(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_MSGS_SUBSTRING.get()))?;
        keyword_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsSpecElt",
    decl = "Lean.Fmt.fmtGuardMsgsSpecElt",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:566"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsSpecElt", boxed)]
pub fn fmt_guard_msgs_spec_elt(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let elt = p::get_stx_arg_bang(stx, 0)?;
        fmt(m, elt)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsSpec",
    decl = "Lean.Fmt.fmtGuardMsgsSpec",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:569"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsSpec", boxed)]
pub fn fmt_guard_msgs_spec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_MSGS_SPEC.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let elts = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::collection(
            lb_tk,
            ",",
            elts,
            rb_tk,
            l::ArrayLitFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.guardMsgsCmd",
    decl = "Lean.Fmt.fmtGuardMsgsCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:578"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardMsgsCmd", boxed)]
pub fn fmt_guard_msgs_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_MSGS_CMD.get()))?;
        let doc = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let spec = opt_of(&stx, 2, Some(K_GUARD_MSGS_SPEC.get()))?;
        // `#guard_msgs` compares the text of its doc comment with the messages of `cmd`.
        let doc = fmt_with_opt(
            m,
            &|m, stx| fmt_doc_comment_with(m, true, "/--", "-/", stx),
            N_FMT_DOC_COMMENT.get().clone(),
            doc,
        )?;
        let tk = fmt(m, arg(&stx, 1))?;
        let spec = fmt_opt(m, spec)?;
        let head = pseudo_app(&[tk, spec]);
        let in_tk = fmt(m, arg(&stx, 3))?;
        let cmd = fmt(m, arg(&stx, 4))?;
        let body = l::keyword_separated(
            head,
            in_tk,
            cmd,
            l::KeywordSeparatedFormat {
                allow_flattening: false,
                nested_rhs: false,
            },
        );
        Ok(l::lines(&[doc, body]))
    })
}

/// `kw%$tk in%$inTk $cmd:command`, after its kind check.
fn keyword_in_command(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let in_tk = fmt(m, arg(stx, 1))?;
    let cmd = fmt(m, arg(stx, 2))?;
    Ok(l::lines(&[l::spaced_atomic(&[tk, in_tk]), cmd]))
}

#[lean_obj::builtin_fmt(
    "Lean.guardPanicCmd",
    decl = "Lean.Fmt.fmtGuardPanicCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:596"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardPanicCmd", boxed)]
pub fn fmt_guard_panic_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_PANIC_CMD.get()))?;
        keyword_in_command(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.infoTreesCmd",
    decl = "Lean.Fmt.fmtInfoTreesCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Notation.lean:605"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInfoTreesCmd", boxed)]
pub fn fmt_info_trees_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INFO_TREES_CMD.get()))?;
        keyword_in_command(m, &stx)
    })
}
/// `instInhabitedEndsInIdent`, the derived `Inhabited EndsInIdent`: `EndsInIdent.empty` (tag 0).
#[lean_obj::lean_export(
    "_private.Lean.Fmt.Formatters.Init.Notation.0.Lean.Fmt.instInhabitedEndsInIdent",
    module = "Lean.Fmt.Formatters.Init.Notation"
)]
pub fn inst_inhabited_ends_in_ident() -> u8 {
    0
}

/// `instInhabitedEndsInIdent.default`: `EndsInIdent.empty` (tag 0).
#[lean_obj::lean_export(
    "Lean.Fmt.instInhabitedEndsInIdent.default",
    module = "Lean.Fmt.Formatters.Init.Notation"
)]
pub fn inst_inhabited_ends_in_ident_default() -> u8 {
    0
}
