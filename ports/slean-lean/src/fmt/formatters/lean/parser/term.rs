//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Term.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of terms, their literals and their declarations.

use crate::elab::quot::{matches_ident, num_args};
use crate::fmt::basic::{
    fmt_array_with_retained_intermediate_newlines_and_comments_with, fmt_raw,
    fmt_trailing_with_retained_newlines_and_comments, fmt_tsep_array_with, fmt_with,
    get_line_info_bang,
};
use crate::fmt::comments::normalize_comment_content;
use crate::fmt::common_formatters::{
    fmt_app_like, fmt_array_lit, fmt_decl_with_attributes, fmt_fixed_app, fmt_local_signature,
    fmt_named_argument_term, fmt_proj_like, fmt_term_instruction, join_alt_pats,
};
use crate::fmt::core_basic::{FmtDoc, doc_hard_nl, doc_join_using, doc_text, doc_unindented};
use crate::fmt::error::malformed_input_syntax;
use crate::fmt::formatters::prelude::*;
use crate::fmt::primitives::{Component, Sep, SepArray};
use crate::fmt::range_tree::{range_start, range_stop};
use basic::mk_struct_inst_field_decl;
use lean_obj::{LArray, LString};
use lean_types::OptionApi as _;
use lean_types::init::prelude::{NameApi as _, PosRawApi as _};
use lean_types::lean::data::position::FileMapApi as _;
use lean_types::lean::fmt::fmt_m::attribute::{
    FmtContextApi as _, QuantifierBinders, QuantifierBindersApi as _, QuantifierComponents,
    QuantifierComponentsApi as _, QuantifierHeadComponents, QuantifierHeadComponentsApi as _,
    TaggedDocApi as _,
};
use lean_types::lean::fmt::fmt_m::line_info::SyntaxLineInfoApi as _;
use lean_types::lean::fmt::fmt_m::primitives::StickynessKind;
use lean_types::lean_std::data::hash_set::basic::{HashSet as LHashSet, HashSetApi as _};
use slean_rt::containers::hash_map::HashMapExt;

pub mod basic;

crate::static_name! {
    K_NUM = "num";
    K_SCIENTIFIC = "scientific";
    K_STR = "str";
    K_NAME = "name";
    K_CHAR = "char";
    K_IDENT = "ident";
    K_GROUP = "group";
    K_HYGIENE_INFO = "hygieneInfo";
    K_QUOTED_NAME = "Lean.Parser.Term.quotedName";
    K_PAREN = "Lean.Parser.Term.paren";
    K_HYGIENIC_LPAREN = "Lean.Parser.Term.hygienicLParen";
    K_NAMED_ARGUMENT = "Lean.Parser.Term.namedArgument";
    K_PROJ = "Lean.Parser.Term.proj";
    K_APP = "Lean.Parser.Term.app";
    K_TYPE = "Lean.Parser.Term.type";
    K_SORT = "Lean.Parser.Term.sort";
    K_TYPE_ASCRIPTION = "Lean.Parser.Term.typeAscription";
    K_ARROW = "Lean.Parser.Term.arrow";
    K_DEP_ARROW = "Lean.Parser.Term.depArrow";
    K_FORALL = "Lean.Parser.Term.forall";
    K_TYPE_SPEC = "Lean.Parser.Term.typeSpec";
    K_EXPLICIT = "Lean.Parser.Term.explicit";
    K_CDOT = "Lean.Parser.Term.cdot";
    K_BORROWED = "Lean.Parser.Term.borrowed";
    K_FUN = "Lean.Parser.Term.fun";
    K_BASIC_FUN = "Lean.Parser.Term.basicFun";
    K_MATCH_ALTS = "Lean.Parser.Term.matchAlts";
    K_MATCH_ALT = "Lean.Parser.Term.matchAlt";
    K_DOT_IDENT = "Lean.Parser.Term.dotIdent";
    K_EXPLICIT_UNIV = "Lean.Parser.Term.explicitUniv";
    K_PIPE_PROJ = "Lean.Parser.Term.pipeProj";
    K_ANONYMOUS_CTOR = "Lean.Parser.Term.anonymousCtor";
    K_TUPLE = "Lean.Parser.Term.tuple";
    K_NAMED_PATTERN = "Lean.Parser.Term.namedPattern";
    K_LET_OPTS = "Lean.Parser.Term.letOpts";
    K_LET_POS_OPT = "Lean.Parser.Term.letPosOpt";
    K_LET_NEG_OPT = "Lean.Parser.Term.letNegOpt";
    K_LET_OPT_EQ = "Lean.Parser.Term.letOptEq";
    K_LET_CONFIG = "Lean.Parser.Term.letConfig";
    K_LET_DECL = "Lean.Parser.Term.letDecl";
    K_LET = "Lean.Parser.Term.let";
    K_HAVE = "Lean.Parser.Term.have";
    K_LET_REC_DECL = "Lean.Parser.Term.letRecDecl";
    K_LET_REC_DECLS = "Lean.Parser.Term.letRecDecls";
    K_LETREC = "Lean.Parser.Term.letrec";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_ATTRIBUTES = "Lean.Parser.Term.attributes";
    K_SUFFIX = "Lean.Parser.Termination.suffix";
    K_BY_TACTIC = "Lean.Parser.Term.byTactic";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_SHOW = "Lean.Parser.Term.show";
    K_FROM_TERM = "Lean.Parser.Term.fromTerm";
    K_BY_TACTIC_PRIME = "Lean.Parser.Term.byTactic'";
    K_MATCH_DISCR = "Lean.Parser.Term.matchDiscr";
    K_GENERALIZING_PARAM = "Lean.Parser.Term.generalizingParam";
    K_MOTIVE = "Lean.Parser.Term.motive";
    K_MATCH = "Lean.Parser.Term.match";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_SCOPED = "Lean.Parser.Term.scoped";
    K_LOCAL = "Lean.Parser.Term.local";
    K_ATTR_INSTANCE = "Lean.Parser.Term.attrInstance";
    K_TERMINATION_BY = "Lean.Parser.Termination.terminationBy";
    K_PARTIAL_FIXPOINT = "Lean.Parser.Termination.partialFixpoint";
    K_COINDUCTIVE_FIXPOINT = "Lean.Parser.Termination.coinductiveFixpoint";
    K_INDUCTIVE_FIXPOINT = "Lean.Parser.Termination.inductiveFixpoint";
    K_DECREASING_BY = "Lean.Parser.Termination.decreasingBy";
    K_LET_ID = "Lean.Parser.Term.letId";
    K_HOLE = "Lean.Parser.Term.hole";
    K_LET_ID_DECL = "Lean.Parser.Term.letIdDecl";
    K_LET_EQNS_DECL = "Lean.Parser.Term.letEqnsDecl";
    K_LET_PAT_DECL = "Lean.Parser.Term.letPatDecl";
    K_WHERE_FINALLY = "Lean.Parser.Term.whereFinally";
    K_WHERE_DECLS = "Lean.Parser.Term.whereDecls";
    K_STRUCT_INST_FIELD_DEF = "Lean.Parser.Term.structInstFieldDef";
    K_STRUCT_INST_FIELD_EQNS = "Lean.Parser.Term.structInstFieldEqns";
    K_STRUCT_INST = "Lean.Parser.Term.structInst";
    K_STRUCT_INST_FIELDS = "Lean.Parser.Term.structInstFields";
    K_STRUCT_INST_FIELD = "Lean.Parser.Term.structInstField";
    K_STRUCT_INST_L_VAL = "Lean.Parser.Term.structInstLVal";
    K_OPT_ELLIPSIS = "Lean.Parser.Term.optEllipsis";
    K_PRIVATE_DECL = "Lean.Parser.Term.privateDecl";
    K_COMPLETION = "Lean.Parser.Term.completion";
    K_PIPE_COMPLETION = "Lean.Parser.Term.pipeCompletion";
    K_UNSAFE = "Lean.Parser.Term.unsafe";
    K_PANIC = "Lean.Parser.Term.panic";
    K_NOINDEX = "Lean.Parser.Term.noindex";
    K_BINOP = "Lean.Parser.Term.binop";
    K_BINOP_LAZY = "Lean.Parser.Term.binop_lazy";
    K_BINREL = "Lean.Parser.Term.binrel";
    K_BINREL_NO_PROP = "Lean.Parser.Term.binrel_no_prop";
    K_LEFTACT = "Lean.Parser.Term.leftact";
    K_RIGHTACT = "Lean.Parser.Term.rightact";
    K_UNOP = "Lean.Parser.Term.unop";
    K_FOR_IN_MACRO = "Lean.Parser.Term.forInMacro";
    K_FOR_IN_MACRO_PRIME = "Lean.Parser.Term.forInMacro'";
    K_TYPE_OF = "Lean.Parser.Term.typeOf";
    K_ENSURE_TYPE_OF = "Lean.Parser.Term.ensureTypeOf";
    K_ENSURE_EXPECTED_TYPE = "Lean.Parser.Term.ensureExpectedType";
    K_NO_IMPLICIT_LAMBDA = "Lean.Parser.Term.noImplicitLambda";
    K_VALUE_OF = "Lean.Parser.Term.valueOf";
    K_SHOW_TERM_ELAB_IMPL = "Lean.Parser.Term.showTermElabImpl";
    K_DEFAULT_OR_OF_NONEMPTY = "Lean.Parser.Term.defaultOrOfNonempty";
    K_NO_ERROR_IF_UNUSED = "Lean.Parser.Term.noErrorIfUnused";
    K_CONTRACT_E_POSTS = "Lean.Parser.Term.contractEPosts";
    K_THROW_NAMED_ERROR_MACRO = "Lean.Parser.Term.throwNamedErrorMacro";
    K_THROW_NAMED_ERROR_AT_MACRO = "Lean.Parser.Term.throwNamedErrorAtMacro";
    K_LOG_NAMED_ERROR_MACRO = "Lean.Parser.Term.logNamedErrorMacro";
    K_LOG_NAMED_ERROR_AT_MACRO = "Lean.Parser.Term.logNamedErrorAtMacro";
    K_LOG_NAMED_WARNING_MACRO = "Lean.Parser.Term.logNamedWarningMacro";
    K_LOG_NAMED_WARNING_AT_MACRO = "Lean.Parser.Term.logNamedWarningAtMacro";
    K_INACCESSIBLE = "Lean.Parser.Term.inaccessible";
    K_DBG_TRACE = "Lean.Parser.Term.dbgTrace";
    K_ASSERT = "Lean.Parser.Term.assert";
    K_DEBUG_ASSERT = "Lean.Parser.Term.debugAssert";
    K_CLEAR = "Lean.Parser.Term.clear";
    K_NOMATCH = "Lean.Parser.Term.nomatch";
    K_STATE_REF_T = "Lean.Parser.Term.stateRefT";
    K_MACRO_DOLLAR_ARG = "Lean.Parser.Term.macroDollarArg";
    K_LET_M_VAR = "Lean.Parser.Term.letMVar";
    K_WAIT_IF_TYPE_M_VAR = "Lean.Parser.Term.waitIfTypeMVar";
    K_WAIT_IF_TYPE_CONTAINS_M_VAR = "Lean.Parser.Term.waitIfTypeContainsMVar";
    K_WAIT_IF_CONTAINS_M_VAR = "Lean.Parser.Term.waitIfContainsMVar";
    K_WAIT_FOR_EXPECTED_TYPE = "Lean.Parser.Term.waitForExpectedType";
    K_WITH_DECL_NAME = "Lean.Parser.Term.withDeclName";
    K_LEADING_PARSER = "Lean.Parser.Term.leading_parser";
    K_TRAILING_PARSER = "Lean.Parser.Term.trailing_parser";
    K_WITH_ANONYMOUS_ANTIQUOT = "Lean.Parser.Term.withAnonymousAntiquot";
    K_OPT_CONFIG = "Lean.Parser.Term.optConfig";
    K_CONFIG_ITEM = "Lean.Parser.Term.configItem";
    K_POS_CONFIG_ITEM = "Lean.Parser.Term.posConfigItem";
    K_NEG_CONFIG_ITEM = "Lean.Parser.Term.negConfigItem";
    K_VAL_CONFIG_ITEM = "Lean.Parser.Term.valConfigItem";
    K_SUFFICES = "Lean.Parser.Term.suffices";
    K_SUFFICES_DECL = "Lean.Parser.Term.sufficesDecl";
    K_HAVE_I = "Lean.Parser.Term.haveI";
    K_LET_I = "Lean.Parser.Term.letI";
    K_LET_FUN = "Lean.Parser.Term.let_fun";
    K_LET_DELAYED = "Lean.Parser.Term.let_delayed";
    K_LET_TMP = "Lean.Parser.Term.let_tmp";
    K_MATCH_EXPR_PAT = "Lean.Parser.Term.matchExprPat";
    K_MATCH_EXPR_ALT = "Lean.Parser.Term.matchExprAlt";
    K_MATCH_EXPR_ELSE_ALT = "Lean.Parser.Term.matchExprElseAlt";
    K_MATCH_EXPR_ALTS = "Lean.Parser.Term.matchExprAlts";
    K_MATCH_EXPR = "Lean.Parser.Term.matchExpr";
    K_LET_EXPR = "Lean.Parser.Term.letExpr";
    N_ID_RUN = "Id.run";
    N_FMT_LET_REC_DECL = "Lean.Fmt.fmtLetRecDecl";
    N_FMT_LET_REC_DECLS = "Lean.Fmt.fmtLetRecDecls";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// The infix operation of an arrow: sparse, its final operand separated, chaining with
/// `extended_chain_kind`.
fn arrow_infix_operation(rhs_prec: u64, extended_chain_kind: &Name) -> InfixOperation {
    let precs = InfixOperationPrecs::mk(
        lean_obj::Nat::from_u64(25),
        lean_obj::Nat::from_u64(0),
        lean_obj::Nat::from_u64(rhs_prec),
    );
    let empty: lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj> =
        HashMapExt::empty();
    let extended_chain_kinds =
        LHashSet::mk(empty.insert(extended_chain_kind.clone(), Obj::boxed(0)));
    InfixOperation::mk(
        true,
        true,
        lean_types::Option::some(precs),
        extended_chain_kinds,
    )
}

/// `(%$lbTk`: a `hygienicLParen` whose hygiene info is the anonymous identifier; its `(`.
fn hygienic_lparen_tk(stx: &Syntax) -> R<Syntax> {
    check(is_of_kind(stx, K_HYGIENIC_LPAREN.get()))?;
    let info = arg(stx, 1);
    check(is_of_kind(&info, K_HYGIENE_INFO.get()))?;
    check(matches_ident(&arg(&info, 0), &Name::anonymous()))?;
    Ok(arg(stx, 0))
}

/// `$[: $type]?` at argument `i` as a `typeSpec`: its `:` and its type.
fn opt_type_spec(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    Ok(match opt_of(stx, i, Some(K_TYPE_SPEC.get()))? {
        Some(spec) => (Some(arg(&spec, 0)), Some(arg(&spec, 1))),
        None => (None, None),
    })
}

#[lean_obj::builtin_fmt(
    "num",
    decl = "Lean.Fmt.fmtNum",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:22"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNum", boxed)]
pub fn fmt_num(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "scientific",
    decl = "Lean.Fmt.fmtScientific",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:25"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtScientific", boxed)]
pub fn fmt_scientific(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

/// `Lean.Fmt.fmtStr`'s namespace: the lexing of a string literal's content into elements and
/// their rendering with string gaps.
pub mod fmt_str {
    use crate::fmt::core_basic::{
        FmtDoc, cost_of_overflow_fallback_penalty, doc_append, doc_costing, doc_empty,
        doc_flattened, doc_hard_nl, doc_join, doc_nested, doc_one_of, doc_text,
    };
    use lean_obj::{LString, Nat};
    pub use lean_types::lean::fmt::formatters::lean::parser::term::Element;
    use lean_types::lean::fmt::formatters::lean::parser::term::{ElementApi as _, ElementView};

    /// `isGapWhitespace`: whitespace that a string gap consumes at the start of a line (mirrors
    /// `Lean.Parser.stringGapFn`).
    fn is_gap_whitespace(c: char) -> bool {
        slean_init::core_data::init::data::char::basic::char_is_whitespace(c) && c != '\n'
    }

    /// `isQuotableChar`: mirrors `Lean.Parser.isQuotableCharDefault`, plus `{`, which can only be
    /// escaped in interpolated string literals (`Lean.Parser.isQuotableCharForStrInterpolant`).
    fn is_quotable_char(c: char) -> bool {
        c == '\\' || c == '"' || c == '\'' || c == 'r' || c == 'n' || c == 't' || c == '{'
    }

    /// `pushWordUnit`: appends `unit` to the last word, or pushes it as a new word.
    fn push_word_unit(acc: &mut Vec<Element>, unit: &str) {
        if let Some(last) = acc.last_mut()
            && let ElementView::Word { s } = last.view()
        {
            let word = format!("{}{unit}", s.as_str());
            *last = Element::word(LString::new(&word));
            return;
        }
        acc.push(Element::word(LString::new(unit)));
    }

    /// `pushWsChar`: appends `c` to the last whitespace run or to the whitespace after the last
    /// newline, or pushes it as a new whitespace run.
    fn push_ws_char(acc: &mut Vec<Element>, c: char) {
        if let Some(last) = acc.last_mut() {
            match last.view() {
                ElementView::Ws { s } => {
                    let ws = format!("{}{c}", s.as_str());
                    *last = Element::ws(LString::new(&ws));
                    return;
                }
                ElementView::Nl { cr, post } => {
                    let post = format!("{}{c}", post.as_str());
                    *last = Element::nl(cr, LString::new(&post));
                    return;
                }
                _ => {}
            }
        }
        acc.push(Element::ws(LString::new(&c.to_string())));
    }

    /// The index of the first character at or after `i` that a string gap does not consume.
    fn skip_gap_whitespace(cs: &[char], mut i: usize) -> usize {
        while i < cs.len() && is_gap_whitespace(cs[i]) {
            i += 1;
        }
        i
    }

    /// `lex`: lexes the content of a (possibly interpolated) string literal token into elements,
    /// appending them to `acc`. `cs` must not include the delimiters of the token (the quotation
    /// marks, and the braces delimiting the chunks of an interpolated string literal). Yields
    /// `None` if the content is not well-formed.
    pub fn lex(cs: &[char], mut acc: Vec<Element>) -> Option<Vec<Element>> {
        let mut i = 0;
        loop {
            match &cs[i..] {
                [] => return Some(acc),
                // An unescaped quote cannot occur within the content of a string literal.
                ['"', ..] => return None,
                ['\\', '\n', ..] => {
                    // A string gap consumes all whitespace at the start of the next line.
                    i = skip_gap_whitespace(cs, i + 2);
                    acc.push(Element::gap());
                }
                ['\\', 'n', ..] => {
                    i += 2;
                    acc.push(Element::nl(false, LString::new("")));
                }
                ['\\', 'x', c1, c2, ..] => {
                    push_word_unit(&mut acc, &format!("\\x{c1}{c2}"));
                    i += 4;
                }
                ['\\', 'u', c1, c2, c3, c4, ..] => {
                    push_word_unit(&mut acc, &format!("\\u{c1}{c2}{c3}{c4}"));
                    i += 6;
                }
                // An escaped `\r` directly before a newline is part of a CRLF sequence and is
                // kept together with the newline.
                ['\\', 'r', '\\', 'n', ..] => {
                    i += 4;
                    acc.push(Element::nl(true, LString::new("")));
                }
                ['\\', 'r', '\n', ..] => {
                    i += 3;
                    acc.push(Element::nl(true, LString::new("")));
                }
                ['\\', 'r', '\\', '\n', ..] => {
                    // A string gap between the `\r` and a following `\n` (as produced by earlier
                    // versions of this formatter) is removed so that the CRLF sequence is kept
                    // together.
                    i = skip_gap_whitespace(cs, i + 4);
                    if let ['\\', 'n', ..] = &cs[i..] {
                        i += 2;
                        acc.push(Element::nl(true, LString::new("")));
                    } else {
                        push_word_unit(&mut acc, "\\r");
                        acc.push(Element::gap());
                    }
                }
                ['\\', c, ..] => {
                    if !is_quotable_char(*c) {
                        return None;
                    }
                    push_word_unit(&mut acc, &format!("\\{c}"));
                    i += 2;
                }
                ['\n', ..] => {
                    i += 1;
                    acc.push(Element::nl(false, LString::new("")));
                }
                [c, ..] => {
                    if is_gap_whitespace(*c) {
                        push_ws_char(&mut acc, *c);
                    } else {
                        push_word_unit(&mut acc, &c.to_string());
                    }
                    i += 1;
                }
            }
        }
    }

    /// `softBreakPenalty`: the cost penalty for inserting a string gap at a word boundary. Only
    /// chosen when it reduces the overflow over the page width; the penalty ensures that breaking
    /// the line outside of the string is preferred over splitting the string content.
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.fmtStr.softBreakPenalty",
        module = "Lean.Fmt.Formatters.Lean.Parser.Term"
    )]
    pub fn soft_break_penalty() -> Nat {
        Nat::from_u64(1)
    }

    /// `anchorPenalty`: the cost penalty for moving a trailing newline of the string to the start
    /// of the next line. Only chosen when it reduces the overflow over the page width.
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.fmtStr.anchorPenalty",
        module = "Lean.Fmt.Formatters.Lean.Parser.Term"
    )]
    pub fn anchor_penalty() -> Nat {
        Nat::from_u64(1)
    }

    /// `interpolationBreakPenalty`: the cost penalty for placing an interpolation of an
    /// interpolated string literal on its own line, where it may be broken apart according to the
    /// formatting of the interpolated pattern. Only chosen when it reduces the overflow over the
    /// page width.
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.fmtStr.interpolationBreakPenalty",
        module = "Lean.Fmt.Formatters.Lean.Parser.Term"
    )]
    pub fn interpolation_break_penalty() -> Nat {
        Nat::from_u64(3)
    }

    /// `noBreakPenalty`: the cost penalty for omitting the mandatory string gap before a `\n` in
    /// the flattened alternative of a string literal, so that it is never chosen otherwise.
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.fmtStr.noBreakPenalty",
        module = "Lean.Fmt.Formatters.Lean.Parser.Term"
    )]
    pub fn no_break_penalty() -> Nat {
        Nat::from_u64(1000)
    }

    /// `Doc.text`.
    fn text(s: &str) -> FmtDoc {
        doc_text(LString::new(s))
    }

    /// `penalized`
    fn penalized(amount: Nat, d: FmtDoc) -> FmtDoc {
        let amount = amount.to_u64().map_or(usize::MAX, |a| a as usize);
        doc_costing(cost_of_overflow_fallback_penalty(amount), d)
    }

    /// `gapBreak`: a string gap: `\` at the end of the current line, continuing on the next line.
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.fmtStr.gapBreak",
        module = "Lean.Fmt.Formatters.Lean.Parser.Term"
    )]
    pub fn gap_break() -> FmtDoc {
        doc_append(text("\\"), doc_hard_nl())
    }

    /// `softGapBreak`: a break opportunity at a word boundary before `rest`.
    fn soft_gap_break(rest: FmtDoc) -> FmtDoc {
        let broken = doc_append(
            doc_append(penalized(soft_break_penalty(), text("\\")), doc_hard_nl()),
            rest.clone(),
        );
        doc_one_of(&[rest, broken])
    }

    /// `isWordLike`: whether `e` is an element that renders like a word: a word or an
    /// interpolation.
    fn is_word_like(e: Option<&Element>) -> bool {
        matches!(
            e.map(|e| e.view()),
            Some(ElementView::Word { .. } | ElementView::Interp { .. })
        )
    }

    /// Whether `e` is a newline.
    fn is_nl(e: Option<&Element>) -> bool {
        matches!(e.map(|e| e.view()), Some(ElementView::Nl { .. }))
    }

    /// Whether `e` is a retained string gap.
    fn is_gap(e: Option<&Element>) -> bool {
        matches!(e.map(|e| e.view()), Some(ElementView::Gap))
    }

    /// `continueAfterBreak`: continues with `rest` after content that ends a line in the primary
    /// layout: if the next element is a word or an interpolation, the current line may also be
    /// filled further.
    fn continue_after_break(next: Option<&Element>, rest: FmtDoc) -> FmtDoc {
        if is_word_like(next) {
            soft_gap_break(rest)
        } else {
            rest
        }
    }

    /// `buildNl`: renders a newline and its trailing whitespace before `rest`. With
    /// `for_flattening`, a newline that separates two content lines is rendered without the
    /// mandatory string gap before it.
    #[allow(clippy::too_many_arguments)]
    fn build_nl(
        cr: bool,
        post: &str,
        is_leading: bool,
        is_trailing: bool,
        prev_is_gap: bool,
        next: Option<&Element>,
        rest: FmtDoc,
        for_flattening: bool,
    ) -> FmtDoc {
        let nl_text = text(&format!("{}{post}", if cr { "\\r\\n" } else { "\\n" }));
        if is_leading {
            // A newline at the start of the string does not separate two content lines, so it is
            // kept together with the content following it and gets no mandatory break; a gap may
            // also be inserted between two leading newlines.
            let can_break = is_word_like(next) || is_nl(next);
            doc_append(
                nl_text,
                if can_break {
                    soft_gap_break(rest)
                } else {
                    rest
                },
            )
        } else if prev_is_gap {
            // The retained gap directly before this newline already broke the line before it, so
            // the line containing this newline may be filled further.
            doc_append(nl_text, continue_after_break(next, rest))
        } else if is_trailing {
            // A newline at the end of the string is kept together with the content before it,
            // with optional gaps between two trailing newlines; when the line overflows, it may
            // still be moved to the start of the next line.
            let can_break = is_nl(next);
            let glued = doc_append(
                nl_text,
                if can_break {
                    soft_gap_break(rest)
                } else {
                    rest
                },
            );
            let anchored = doc_append(
                doc_append(penalized(anchor_penalty(), text("\\")), doc_hard_nl()),
                glued.clone(),
            );
            doc_one_of(&[glued, anchored])
        } else if is_gap(next) {
            // The retained gap directly after this newline provides the mandatory break after it.
            doc_append(nl_text, rest)
        } else if for_flattening {
            doc_append(penalized(no_break_penalty(), nl_text), rest)
        } else {
            // The newline is placed at the start of the next line, before the content of the line
            // that it introduces, which can be broken again at its word boundaries.
            doc_append(
                doc_append(gap_break(), nl_text),
                continue_after_break(next, rest),
            )
        }
    }

    /// `buildInterp`: renders an interpolation `{term}` before `rest`. `rest_after_next` is the
    /// rendering of the elements after the next element, needed when the interpolation is broken
    /// apart and the following whitespace run must be glued to it before the mandatory break.
    fn build_interp(
        term: FmtDoc,
        prev_is_gap: bool,
        next: Option<&Element>,
        next_next: Option<&Element>,
        rest: FmtDoc,
        rest_after_next: FmtDoc,
    ) -> FmtDoc {
        // Primary: the interpolation is flattened and rendered like a word.
        let inline = doc_append(
            doc_join(&[text("{"), doc_flattened(term.clone()), text("}")]),
            rest.clone(),
        );
        // Fallback: the interpolation is placed on its own lines and may be broken apart.
        let leading_break = if prev_is_gap {
            // The retained gap directly before the interpolation already broke the line before it.
            doc_empty()
        } else {
            gap_break()
        };
        let after = match next.map(|e| e.view()) {
            Some(ElementView::Ws { s }) => {
                // The following whitespace can never start a line and must remain glued to the
                // interpolation, with the mandatory break after it.
                if is_word_like(next_next) {
                    doc_append(doc_append(text(s.as_str()), gap_break()), rest_after_next)
                } else {
                    doc_append(text(s.as_str()), rest_after_next)
                }
            }
            Some(ElementView::Word { .. } | ElementView::Interp { .. }) => {
                doc_append(gap_break(), rest)
            }
            // A following newline or retained gap provides its own break; at the end of the
            // string, the closing quote may follow directly after the interpolation.
            _ => rest,
        };
        let alone = doc_join(&[
            leading_break,
            penalized(interpolation_break_penalty(), text("{")),
            term,
            text("}"),
            after,
        ]);
        doc_one_of(&[inline, alone])
    }

    /// `buildWith`: renders the elements of a string literal, including the enclosing quotes, and
    /// yields whether a newline separates two content lines. With `for_flattening`, such newlines
    /// are rendered without the mandatory string gap before them.
    fn build_with(elems: &[Element], for_flattening: bool) -> (FmtDoc, bool) {
        let is_nl_or_gap = |e: &&Element| is_nl(Some(e)) || is_gap(Some(e));
        // A newline is leading/trailing if it is preceded/followed only by other newlines (and
        // gaps inserted between them by a previous formatter run).
        let num_leading = elems.iter().take_while(is_nl_or_gap).count();
        let num_trailing = elems.iter().rev().take_while(is_nl_or_gap).count();
        let mut rest = text("\"");
        // The rendering of the elements after the next element.
        let mut rest_after_next = rest.clone();
        let mut separates_lines = false;
        for i in 0..elems.len() {
            let j = elems.len() - 1 - i;
            let next = elems.get(j + 1);
            let next_next = elems.get(j + 2);
            let is_leading = j < num_leading;
            let is_trailing = j >= elems.len() - num_trailing;
            let prev_is_gap = j > 0 && is_gap(Some(&elems[j - 1]));
            // The case of `build_nl` that renders the mandatory string gap.
            if is_nl(Some(&elems[j]))
                && !is_leading
                && !prev_is_gap
                && !is_trailing
                && !is_gap(next)
            {
                separates_lines = true;
            }
            let new_rest = match elems[j].view() {
                ElementView::Word { s } => doc_append(text(s.as_str()), rest.clone()),
                ElementView::Ws { s } => {
                    doc_append(text(s.as_str()), continue_after_break(next, rest.clone()))
                }
                ElementView::Nl { cr, post } => build_nl(
                    cr,
                    post.as_str(),
                    is_leading,
                    is_trailing,
                    prev_is_gap,
                    next,
                    rest.clone(),
                    for_flattening,
                ),
                ElementView::Gap => doc_append(gap_break(), rest.clone()),
                ElementView::Interp { term } => build_interp(
                    term.clone(),
                    prev_is_gap,
                    next,
                    next_next,
                    rest.clone(),
                    rest_after_next.clone(),
                ),
            };
            rest_after_next = std::mem::replace(&mut rest, new_rest);
        }
        (doc_nested(doc_append(text("\""), rest)), separates_lines)
    }

    /// `build`: renders the elements of a string literal, including the enclosing quotes.
    pub fn build(elems: &[Element]) -> FmtDoc {
        let (doc, separates_lines) = build_with(elems, false);
        if separates_lines {
            // The mandatory string gaps cannot be flattened, so contexts that must be flattened
            // use a separate rendering without them.
            doc_one_of(&[doc, doc_flattened(build_with(elems, true).0)])
        } else {
            doc
        }
    }
}

/// Formats a non-raw string literal by inserting string gaps at word boundaries when the string
/// does not fit within the page width, filling as many words as possible on each line. Newlines
/// in the string content are made explicit with a string gap followed by `\n` at the start of the
/// line that the newline introduces. Newlines at the start and at the end of the string are kept
/// together with the content, and string gaps already present in the input are retained. Raw
/// string literals are retained as-is.
#[lean_obj::builtin_fmt(
    "str",
    decl = "Lean.Fmt.fmtStr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:343"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStr", boxed)]
pub fn fmt_str(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let val = slean_init::core_data::init::meta::defs::syntax_is_lit_q(K_STR.get(), &stx);
        let Some(val) = val.get() else {
            return Err(partial_formatter());
        };
        let val = val.as_str();
        // Raw string literals (`r"..."`) cannot contain string gaps and are retained as-is.
        if !(val.chars().count() >= 2 && val.starts_with('"') && val.ends_with('"')) {
            return fmt_atomic(m, stx);
        }
        let chars: Vec<char> = val.chars().collect();
        let Some(elems) = fmt_str::lex(&chars[1..chars.len() - 1], Vec::new()) else {
            return fmt_atomic(m, stx);
        };
        let doc = p::tagged_text(m, fmt_str::build(&elems), &stx);
        Ok(l::str_lit(p::empty(), doc))
    })
}

#[lean_obj::builtin_fmt(
    "name",
    decl = "Lean.Fmt.fmtName",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:354"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtName", boxed)]
pub fn fmt_name(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "char",
    decl = "Lean.Fmt.fmtChar",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:357"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtChar", boxed)]
pub fn fmt_char(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.quotedName",
    decl = "Lean.Fmt.fmtQuotedName",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:360"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtQuotedName", boxed)]
pub fn fmt_quoted_name(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_QUOTED_NAME.get()))?;
        let n = arg_of(&stx, 0, K_NAME.get())?;
        fmt(m, n)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.paren",
    decl = "Lean.Fmt.fmtParen",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:365"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtParen", boxed)]
pub fn fmt_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PAREN.get()))?;
        let lb_tk = hygienic_lparen_tk(&arg(&stx, 0))?;
        let lb_tk = fmt(m, lb_tk)?;
        let t = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parens(lb_tk, t, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.namedArgument",
    decl = "Lean.Fmt.fmtNamedArgument",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:374"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNamedArgument", boxed)]
pub fn fmt_named_argument(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NAMED_ARGUMENT.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        fmt_named_argument_term(
            m,
            arg(&stx, 0),
            id,
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.ellipsis",
    decl = "Lean.Fmt.fmtEllipsis",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:380"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEllipsis", boxed)]
pub fn fmt_ellipsis(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.proj",
    decl = "Lean.Fmt.fmtProj",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:383"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtProj", boxed)]
pub fn fmt_proj(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PROJ.get()))?;
        let lhs = fmt(m, arg(&stx, 0))?;
        let dot_tk = fmt(m, arg(&stx, 1))?;
        let field = fmt(m, arg(&stx, 2))?;
        Ok(fmt_proj_like(lhs, dot_tk, field))
    })
}

#[lean_obj::builtin_registrar(
    "Lean.Fmt.addBuiltinStickyTermFn",
    arity = "1",
    decl = "Lean.Fmt.stickyIdRun",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:392"
)]
#[lean_obj::lean_export("Lean.Fmt.stickyIdRun", boxed)]
pub fn sticky_id_run(t: &Syntax) -> bool {
    matches_ident(t, N_ID_RUN.get())
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.app",
    decl = "Lean.Fmt.fmtApp",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:397"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtApp", boxed)]
pub fn fmt_app(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APP.get()))?;
        let mut terms = vec![arg(&stx, 0)];
        terms.extend(args(&arg(&stx, 1)));
        fmt_app_like(m, &terms)
    })
}

/// `Type`/`Sort`, alone or applied to a level.
fn universe(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = arg(stx, 0);
    let level = arg(stx, 1);
    if matches_null(&level, 0) {
        return fmt(m, tk);
    }
    check(matches_null(&level, 1))?;
    fmt_app_like(m, &[tk, arg(&level, 0)])
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.type",
    decl = "Lean.Fmt.fmtType",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:402"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtType", boxed)]
pub fn fmt_type(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TYPE.get()))?;
        universe(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.sort",
    decl = "Lean.Fmt.fmtSort",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:408"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSort", boxed)]
pub fn fmt_sort(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SORT.get()))?;
        universe(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.prop",
    decl = "Lean.Fmt.fmtProp",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:414"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtProp", boxed)]
pub fn fmt_prop(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.hygienicLParen",
    decl = "Lean.Fmt.fmtHygienicLParen",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:417"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHygienicLParen", boxed)]
pub fn fmt_hygienic_l_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HYGIENIC_LPAREN.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_HYGIENE_INFO.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.typeAscription",
    decl = "Lean.Fmt.fmtTypeAscription",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:422"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTypeAscription", boxed)]
pub fn fmt_type_ascription(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TYPE_ASCRIPTION.get()))?;
        let lb_tk = arg_of(&stx, 0, K_HYGIENIC_LPAREN.get())?;
        let type_ = opt_of(&stx, 3, None)?;
        let lb_tk = fmt(m, lb_tk)?;
        let lhs = fmt(m, arg(&stx, 1))?;
        let type_ascription_tk = fmt(m, arg(&stx, 2))?;
        let type_ = fmt_opt(m, type_)?;
        let rb_tk = fmt(m, arg(&stx, 4))?;
        let ascription = l::type_ascription(
            lhs,
            type_ascription_tk,
            type_,
            l::InfixOperatorFormat::dense(),
        );
        Ok(l::parens(lb_tk, ascription, rb_tk))
    })
}

/// The parser sets the node precedence to `maxPrec` and checks the actual precedence 25 with an
/// inner `checkPrec`, so that `a → b` can be the left-hand side of any trailing parser.
#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Term.arrow",
    decl = "Lean.Fmt.fmtArrow",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:435"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtArrow", module = "Lean.Fmt.Formatters.Lean.Parser.Term")]
pub fn fmt_arrow() -> InfixOperation {
    arrow_infix_operation(25, K_DEP_ARROW.get())
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Term.depArrow",
    decl = "Lean.Fmt.fmtDepArrow",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:446"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtDepArrow",
    module = "Lean.Fmt.Formatters.Lean.Parser.Term"
)]
pub fn fmt_dep_arrow() -> InfixOperation {
    arrow_infix_operation(0, K_ARROW.get())
}

/// The components of `∀ binders* $[: type]?, body`.
fn forall_components(stx: &Syntax) -> R<QuantifierComponents> {
    check(is_of_kind(stx, K_FORALL.get()))?;
    let (type_ascription_tk, type_) = opt_type_spec(stx, 2)?;
    let binders = LArray::from_vec(vec![LArray::from_vec(vec![LArray::from_vec(args(&arg(
        stx, 1,
    )))])]);
    let head = QuantifierHeadComponents::mk(
        arg(stx, 0),
        QuantifierBinders::binders(binders),
        type_ascription_tk.map_or_else(lean_types::Option::none, lean_types::Option::some),
        type_.map_or_else(lean_types::Option::none, lean_types::Option::some),
        arg(stx, 3),
    );
    Ok(QuantifierComponents::mk(head, arg(stx, 4)))
}

#[lean_obj::builtin_quantifier_fmt(
    "Lean.Parser.Term.forall",
    decl = "Lean.Fmt.fmtForall",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:454"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtForall")]
pub fn fmt_forall(stx: Syntax) -> lean_types::Option<QuantifierComponents> {
    forall_components(&stx).map_or_else(|_| lean_types::Option::none(), lean_types::Option::some)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.explicit",
    decl = "Lean.Fmt.fmtExplicit",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:468"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExplicit", boxed)]
pub fn fmt_explicit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXPLICIT.get()))?;
        let at_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            at_tk,
            t,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

/// `.` matches both `.` and `·`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.cdot",
    decl = "Lean.Fmt.fmtCdot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:476"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCdot", boxed)]
pub fn fmt_cdot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CDOT.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_HYGIENE_INFO.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.borrowed",
    decl = "Lean.Fmt.fmtBorrowed",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:482"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBorrowed", boxed)]
pub fn fmt_borrowed(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BORROWED.get()))?;
        let borrow_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            borrow_tk,
            t,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

/// `fmtFun.isSingleMatchAlt`: `| $_ => $_`, one alternative of one pattern.
fn is_single_match_alt(match_alts: &Syntax) -> bool {
    if !is_of_kind(match_alts, K_MATCH_ALTS.get()) {
        return false;
    }
    let alts = arg(match_alts, 0);
    if !matches_null(&alts, 1) {
        return false;
    }
    let alt = arg(&alts, 0);
    if !is_of_kind(&alt, K_MATCH_ALT.get()) {
        return false;
    }
    let patss = arg(&alt, 1);
    matches_null(&patss, 1) && matches_null(&arg(&patss, 0), 1)
}

/// `fun` also matches `λ`, and `=>` also matches `↦`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.fun",
    decl = "Lean.Fmt.fmtFun",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:492"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFun", boxed)]
pub fn fmt_fun(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FUN.get()))?;
        let body_stx = arg(&stx, 1);
        if is_of_kind(&body_stx, K_BASIC_FUN.get()) {
            let (type_ascription_tk, type_) = opt_type_spec(&body_stx, 1)?;
            let fun_tk = fmt(m, arg(&stx, 0))?;
            let binders = fmt_array(m, &args(&arg(&body_stx, 0)))?;
            let type_ascription_tk = fmt_opt(m, type_ascription_tk)?;
            let type_ = fmt_opt(m, type_)?;
            let arrow_tk = fmt(m, arg(&body_stx, 2))?;
            let body = fmt(m, arg(&body_stx, 3))?;
            let signature = l::local_signature(&[], &[vec![binders]], type_ascription_tk, type_);
            return Ok(l::assignment_declaration(
                l::spaced_atomic(&[fun_tk, signature]),
                arrow_tk,
                body,
                true,
            ));
        }
        check(is_of_kind(&body_stx, K_MATCH_ALTS.get()))?;
        let is_single_match_alt = is_single_match_alt(&body_stx);
        let fun_tk = fmt(m, arg(&stx, 0))?;
        let match_alts = fmt(m, body_stx)?;
        if is_single_match_alt {
            return Ok(p::maybe_flattened(p::combine(vec![
                Component::with_sep_after(Some(fun_tk), Sep::wrapped(p::nl(), p::nested)),
                Component::some(match_alts),
            ])));
        }
        let doc = l::match_declaration(fun_tk, match_alts);
        Ok(p::sticky(doc.clone(), doc, StickynessKind::Coequal))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.dotIdent",
    decl = "Lean.Fmt.fmtDotIdent",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:525"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDotIdent", boxed)]
pub fn fmt_dot_ident(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DOT_IDENT.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let dot_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, id)?;
        Ok(l::prefix_operator(
            dot_tk,
            id,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

/// `fmtUniverseAnnotation?`: `.{levels,*}`.
pub fn fmt_universe_annotation_q(
    m: &mut FmtM<'_>,
    lb_tk_q: Option<Syntax>,
    levels_q: Option<Vec<Syntax>>,
    rb_tk_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let lb_tk = fmt_opt(m, lb_tk_q)?;
    let levels = fmt_sep_array(m, levels_q.as_deref().unwrap_or(&[]))?;
    let rb_tk = fmt_opt(m, rb_tk_q)?;
    Ok(l::collection(
        lb_tk,
        ",",
        levels,
        rb_tk,
        l::ArrayLitFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.explicitUniv",
    decl = "Lean.Fmt.fmtExplicitUniv",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:542"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExplicitUniv", boxed)]
pub fn fmt_explicit_univ(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXPLICIT_UNIV.get()))?;
        let lhs = fmt(m, arg(&stx, 0))?;
        let annotation = fmt_universe_annotation_q(
            m,
            Some(arg(&stx, 1)),
            Some(args(&arg(&stx, 2))),
            Some(arg(&stx, 3)),
        )?;
        Ok(p::mk_self_delimited(l::atomic(&[lhs, annotation]), false))
    })
}

/// `fmtPipeProjLike`: the chain of pipes that `deconstruct_q` splits off `stx`, one per line
/// when they do not fit on one.
pub fn fmt_pipe_proj_like(
    m: &mut FmtM<'_>,
    stx: Syntax,
    deconstruct_q: &dyn Fn(&mut FmtM<'_>, Syntax) -> R<Option<(Syntax, TaggedDoc)>>,
) -> R<TaggedDoc> {
    let mut stx = stx;
    let mut pipes = Vec::new();
    while let Some((stx_prime, pipe)) = deconstruct_q(m, stx.clone())? {
        stx = stx_prime;
        pipes.push(pipe);
    }
    if pipes.is_empty() {
        return Err(partial_formatter());
    }
    let lhs = fmt(m, stx)?;
    pipes.reverse();
    let mut terms = vec![p::hard_nested(lhs)];
    terms.extend(pipes);
    Ok(p::nested(l::horizontal_or_vertical(&terms, true)))
}

/// `deconstructPipeProj`: `stx' |>.id$[.{levels,*}]? args*` as `stx'` and the formatted pipe.
pub fn deconstruct_pipe_proj(m: &mut FmtM<'_>, stx: Syntax) -> R<Option<(Syntax, TaggedDoc)>> {
    if !is_of_kind(&stx, K_PIPE_PROJ.get()) {
        return Ok(None);
    }
    let annotation = arg(&stx, 3);
    let (lb_tk, levels, rb_tk) = if is_none(&annotation) {
        (None, None, None)
    } else if matches_null(&annotation, 3) {
        (
            Some(arg(&annotation, 0)),
            Some(args(&arg(&annotation, 1))),
            Some(arg(&annotation, 2)),
        )
    } else {
        return Ok(None);
    };
    let pipe_proj_tk = fmt(m, arg(&stx, 1))?;
    let id = fmt(m, arg(&stx, 2))?;
    let universe_annotation = fmt_universe_annotation_q(m, lb_tk, levels, rb_tk)?;
    let pipe_head = l::atomic(&[pipe_proj_tk, id, universe_annotation]);
    let pipe = fmt_fixed_app(
        m,
        pipe_head,
        &args(&arg(&stx, 4)),
        l::ApplicationFormat::default(),
    )?;
    Ok(Some((arg(&stx, 0), pipe)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.pipeProj",
    decl = "Lean.Fmt.fmtPipeProj",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:581"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPipeProj", boxed)]
pub fn fmt_pipe_proj(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        fmt_pipe_proj_like(m, stx, &deconstruct_pipe_proj)
    })
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Term.subst",
    decl = "Lean.Fmt.fmtSubst",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:584"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSubst", module = "Lean.Fmt.Formatters.Lean.Parser.Term")]
pub fn fmt_subst() -> InfixOperation {
    infix_operation(false, Some((75, 0, 75)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.anonymousCtor",
    decl = "Lean.Fmt.fmtAnonymousCtor",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:590"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAnonymousCtor", boxed)]
pub fn fmt_anonymous_ctor(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ANONYMOUS_CTOR.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let fields = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::tuple(lb_tk, ",", fields, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.tuple",
    decl = "Lean.Fmt.fmtTuple",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:599"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTuple", boxed)]
pub fn fmt_tuple(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TUPLE.get()))?;
        let lb_tk = hygienic_lparen_tk(&arg(&stx, 0))?;
        let fields_stx = arg(&stx, 1);
        if matches_null(&fields_stx, 0) {
            let lb_tk = fmt(m, lb_tk)?;
            let rb_tk = fmt(m, arg(&stx, 2))?;
            return Ok(l::tuple(lb_tk, ",", SepArray::new(Vec::new()), rb_tk));
        }
        check(matches_null(&fields_stx, 3))?;
        let lb_tk = fmt(m, lb_tk)?;
        let mut fields = vec![arg(&fields_stx, 0), arg(&fields_stx, 1)];
        fields.extend(args(&arg(&fields_stx, 2)));
        let fields = fmt_tsep_array(m, &fields)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::tuple(lb_tk, ",", fields, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.namedPattern",
    decl = "Lean.Fmt.fmtNamedPattern",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:614"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNamedPattern", boxed)]
pub fn fmt_named_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NAMED_PATTERN.get()))?;
        let (id, type_ascription_tk) = match opt_group(&stx, 2, 2)? {
            Some(g) => {
                check(is_of_kind(&arg(&g, 0), K_IDENT.get()))?;
                (Some(arg(&g, 0)), Some(arg(&g, 1)))
            }
            None => (None, None),
        };
        let t1 = fmt(m, arg(&stx, 0))?;
        let at_tk = fmt(m, arg(&stx, 1))?;
        let id = fmt_opt(m, id)?;
        let type_ascription_tk = fmt_opt(m, type_ascription_tk)?;
        let t2 = fmt(m, arg(&stx, 3))?;
        let rhs = l::type_ascription(id, type_ascription_tk, t2, l::InfixOperatorFormat::dense());
        Ok(p::mk_self_delimited(l::atomic(&[t1, at_tk, rhs]), false))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letOptNondep",
    decl = "Lean.Fmt.fmtLetOptNondep",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:626"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetOptNondep", boxed)]
pub fn fmt_let_opt_nondep(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letOptPostponeValue",
    decl = "Lean.Fmt.fmtLetOptPostponeValue",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:629"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetOptPostponeValue", boxed)]
pub fn fmt_let_opt_postpone_value(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letOptUsedOnly",
    decl = "Lean.Fmt.fmtLetOptUsedOnly",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:632"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetOptUsedOnly", boxed)]
pub fn fmt_let_opt_used_only(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letOptZeta",
    decl = "Lean.Fmt.fmtLetOptZeta",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:635"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetOptZeta", boxed)]
pub fn fmt_let_opt_zeta(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letOptGeneralize",
    decl = "Lean.Fmt.fmtLetOptGeneralize",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:638"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetOptGeneralize", boxed)]
pub fn fmt_let_opt_generalize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letOpts",
    decl = "Lean.Fmt.fmtLetOpts",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:641"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetOpts", boxed)]
pub fn fmt_let_opts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_OPTS.get()))?;
        let opt = p::get_stx_arg_bang(&stx, 0)?;
        fmt(m, opt)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letPosOpt",
    decl = "Lean.Fmt.fmtLetPosOpt",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:648"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetPosOpt", boxed)]
pub fn fmt_let_pos_opt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_POS_OPT.get()))?;
        let opt = arg_of(&stx, 1, K_LET_OPTS.get())?;
        let plus_tk = fmt(m, arg(&stx, 0))?;
        let opt = fmt(m, opt)?;
        Ok(l::prefix_operator(
            plus_tk,
            opt,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letNegOpt",
    decl = "Lean.Fmt.fmtLetNegOpt",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:656"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetNegOpt", boxed)]
pub fn fmt_let_neg_opt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_NEG_OPT.get()))?;
        let opt = arg_of(&stx, 1, K_LET_OPTS.get())?;
        let minus_tk = fmt(m, arg(&stx, 0))?;
        let opt = fmt(m, opt)?;
        Ok(l::prefix_operator(
            minus_tk,
            opt,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letOptEq",
    decl = "Lean.Fmt.fmtLetOptEq",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:664"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetOptEq", boxed)]
pub fn fmt_let_opt_eq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_OPT_EQ.get()))?;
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
    "Lean.Parser.Term.letConfig",
    decl = "Lean.Fmt.fmtLetConfig",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:670"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetConfig", boxed)]
pub fn fmt_let_config(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_CONFIG.get()))?;
        let items = p::get_stx_arg_bang(&stx, 0)?;
        let items = fmt_array(m, &args(&items))?;
        Ok(l::fill(&items))
    })
}

/// `fmtLetTerm`: `keywordTk config? decl; body`.
pub fn fmt_let_term(
    m: &mut FmtM<'_>,
    keyword_tk: Syntax,
    config_q: Option<Syntax>,
    decl: Syntax,
    semicolon_tk: Syntax,
    body: Syntax,
) -> R<TaggedDoc> {
    let mut components = vec![keyword_tk.clone()];
    components.extend(config_q.clone());
    components.push(decl.clone());
    let keyword_tk = fmt(m, keyword_tk)?;
    let config = fmt_opt(m, config_q)?;
    let decl = fmt(m, decl)?;
    let full_decl = l::let_decl(keyword_tk, config, decl, l::LetTermFormat::default());
    fmt_term_instruction(m, full_decl, &components, Some(semicolon_tk), body)
}

/// `kw $config:letConfig $decl:letDecl ;%$semicolonTk $body:term`
fn let_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let config = arg_of(stx, 1, K_LET_CONFIG.get())?;
    let decl = arg_of(stx, 2, K_LET_DECL.get())?;
    fmt_let_term(m, arg(stx, 0), Some(config), decl, arg(stx, 3), arg(stx, 4))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.let",
    decl = "Lean.Fmt.fmtLet",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:689"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLet", boxed)]
pub fn fmt_let(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET.get()))?;
        let_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.have",
    decl = "Lean.Fmt.fmtHave",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:696"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHave", boxed)]
pub fn fmt_have(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HAVE.get()))?;
        let_like(m, &stx)
    })
}

/// `fmtLetRecDecl`: `docComment? attributes? letDecl terminationSuffix`.
pub fn fmt_let_rec_decl(m: &mut FmtM<'_>, compact: bool, stx: Syntax) -> R<TaggedDoc> {
    check(is_of_kind(&stx, K_LET_REC_DECL.get()))?;
    let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
    let attributes = opt_of(&stx, 1, Some(K_ATTRIBUTES.get()))?;
    let let_decl = arg_of(&stx, 2, K_LET_DECL.get())?;
    let termination_suffix = arg_of(&stx, 3, K_SUFFIX.get())?;
    let doc_comment = fmt_opt(m, doc_comment)?;
    let let_decl = fmt(m, let_decl)?;
    // May be `empty`.
    let termination_suffix = fmt(m, termination_suffix)?;
    let decl_with_attributes = fmt_decl_with_attributes(m, attributes, let_decl, compact)?;
    Ok(l::lines(&[
        doc_comment,
        decl_with_attributes,
        termination_suffix,
    ]))
}

/// `fmtLetRecDecls`: the declarations, one per line.
pub fn fmt_let_rec_decls(m: &mut FmtM<'_>, compact: bool, stx: Syntax) -> R<TaggedDoc> {
    check(is_of_kind(&stx, K_LET_REC_DECLS.get()))?;
    let decls = fmt_tsep_array_with(
        m,
        &|m, decl| fmt_let_rec_decl(m, compact, decl),
        N_FMT_LET_REC_DECL.get().clone(),
        &args(&arg(&stx, 0)),
    )?;
    Ok(l::sep_lines(",", decls, true))
}

/// `fmtFullLetRecDecl.isSimpleDecl`: one declaration, without doc comment or `decreasing_by`.
fn is_simple_decl(decls: &Syntax) -> bool {
    if !is_of_kind(decls, K_LET_REC_DECLS.get()) {
        return false;
    }
    let decls = arg(decls, 0);
    if !matches_null(&decls, 1) {
        return false;
    }
    let decl = arg(&decls, 0);
    if !is_of_kind(&decl, K_LET_REC_DECL.get()) || !matches_null(&arg(&decl, 0), 0) {
        return false;
    }
    let attributes = arg(&decl, 1);
    if !is_none(&attributes)
        && !(matches_null(&attributes, 1) && is_of_kind(&arg(&attributes, 0), K_ATTRIBUTES.get()))
    {
        return false;
    }
    if !is_of_kind(&arg(&decl, 2), K_LET_DECL.get()) {
        return false;
    }
    let suffix = arg(&decl, 3);
    if !is_of_kind(&suffix, K_SUFFIX.get()) {
        return false;
    }
    let termination_by = arg(&suffix, 0);
    (is_none(&termination_by) || matches_null(&termination_by, 1))
        && matches_null(&arg(&suffix, 1), 0)
}

/// `fmtFullLetRecDecl`: `tks decls`, the declarations on the next line unless there is a single
/// simple one.
pub fn fmt_full_let_rec_decl(m: &mut FmtM<'_>, tks: &[Syntax], decls: Syntax) -> R<TaggedDoc> {
    let tks = fmt_array(m, tks)?;
    let kw_tks = l::spaced_atomic(&tks);
    let is_simple_decl = is_simple_decl(&decls);
    let decls = fmt_with(
        m,
        &|m, decls| fmt_let_rec_decls(m, true, decls),
        N_FMT_LET_REC_DECLS.get().clone(),
        decls,
    )?;
    Ok(l::let_decl(
        kw_tks,
        p::empty(),
        decls,
        l::LetTermFormat {
            separate_signature_and_decl: !is_simple_decl,
        },
    ))
}

/// `let rec` is one `group` node.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letrec",
    decl = "Lean.Fmt.fmtLetrec",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:735"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetrec", boxed)]
pub fn fmt_letrec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LETREC.get()))?;
        let let_rec = arg_of(&stx, 0, K_GROUP.get())?;
        let decls = arg_of(&stx, 1, K_LET_REC_DECLS.get())?;
        let (let_tk, rec_tk) = (arg(&let_rec, 0), arg(&let_rec, 1));
        let components = [let_tk.clone(), rec_tk.clone(), decls.clone()];
        let full_decl = fmt_full_let_rec_decl(m, &[let_tk, rec_tk], decls)?;
        fmt_term_instruction(m, full_decl, &components, Some(arg(&stx, 2)), arg(&stx, 3))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.byTactic",
    decl = "Lean.Fmt.fmtByTactic",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:747"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtByTactic", boxed)]
pub fn fmt_by_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BY_TACTIC.get()))?;
        let tactic_seq = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        let by_tk = fmt(m, arg(&stx, 0))?;
        let tactic_seq = fmt(m, tactic_seq)?;
        Ok(l::keyword_prefixed_seq(
            by_tk,
            tactic_seq,
            l::KeywordPrefixedSeqFormat::Sticky,
        ))
    })
}

/// `show goal from proof` and `show goal by tacticSeq`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.show",
    decl = "Lean.Fmt.fmtShow",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:755"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtShow", boxed)]
pub fn fmt_show(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW.get()))?;
        let rhs = arg(&stx, 2);
        if !is_of_kind(&rhs, K_FROM_TERM.get()) {
            check(is_of_kind(&rhs, K_BY_TACTIC_PRIME.get()))?;
            check(is_of_kind(&arg(&rhs, 1), K_TACTIC_SEQ.get()))?;
        }
        let show_tk = fmt(m, arg(&stx, 0))?;
        let goal = fmt(m, arg(&stx, 1))?;
        let lhs = pseudo_app(&[show_tk, goal]);
        let keyword_tk = fmt(m, arg(&rhs, 0))?;
        let rhs = fmt(m, arg(&rhs, 1))?;
        Ok(l::keyword_separated(
            lhs,
            keyword_tk,
            rhs,
            l::KeywordSeparatedFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.matchDiscr",
    decl = "Lean.Fmt.fmtMatchDiscr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:773"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMatchDiscr", boxed)]
pub fn fmt_match_discr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MATCH_DISCR.get()))?;
        let (id, colon_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let id = fmt_opt(m, id)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let discr = fmt(m, arg(&stx, 1))?;
        Ok(l::type_ascription(
            id,
            colon_tk,
            discr,
            l::InfixOperatorFormat::dense(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.trueVal",
    decl = "Lean.Fmt.fmtTrueVal",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:782"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTrueVal", boxed)]
pub fn fmt_true_val(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.falseVal",
    decl = "Lean.Fmt.fmtFalseVal",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:785"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFalseVal", boxed)]
pub fn fmt_false_val(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

/// `(%$lbTk kw :=%$colonEqTk rhs )%$rbTk` as a named argument.
fn named_argument_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    fmt_named_argument_term(
        m,
        arg(stx, 0),
        arg(stx, 1),
        arg(stx, 2),
        arg(stx, 3),
        arg(stx, 4),
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.generalizingParam",
    decl = "Lean.Fmt.fmtGeneralizingParam",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:788"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGeneralizingParam", boxed)]
pub fn fmt_generalizing_param(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GENERALIZING_PARAM.get()))?;
        named_argument_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.motive",
    decl = "Lean.Fmt.fmtMotive",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:794"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMotive", boxed)]
pub fn fmt_motive(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MOTIVE.get()))?;
        named_argument_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.match",
    decl = "Lean.Fmt.fmtMatch",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:800"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMatch", boxed)]
pub fn fmt_match(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MATCH.get()))?;
        let generalizing_param = opt_of(&stx, 1, Some(K_GENERALIZING_PARAM.get()))?;
        let motive = opt_of(&stx, 2, Some(K_MOTIVE.get()))?;
        let match_alts = arg_of(&stx, 5, K_MATCH_ALTS.get())?;
        let match_tk = fmt(m, arg(&stx, 0))?;
        let generalizing_param = fmt_opt(m, generalizing_param)?;
        let motive = fmt_opt(m, motive)?;
        let match_lhs = pseudo_app(&[match_tk, generalizing_param, motive]);
        let match_discrs = fmt_tsep_array(m, &args(&arg(&stx, 3)))?;
        let with_tk = fmt(m, arg(&stx, 4))?;
        let match_alts = fmt(m, match_alts)?;
        let r#match = l::keyword_prefixed_sep_fill(
            match_lhs,
            ",",
            match_discrs,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        );
        Ok(l::keyword_separated(
            r#match,
            with_tk,
            match_alts,
            l::KeywordSeparatedFormat {
                allow_flattening: false,
                nested_rhs: false,
            },
        ))
    })
}

/// Formats a doc comment that starts with `opener` and ends with `closer`, e.g. `/-- … -/` for a
/// doc comment or `/-! … -/` for a module doc comment. If `verbatim`, keeps its text from the
/// first to the last non-whitespace character as it is, including the indentation of its lines,
/// instead of normalizing it.
///
/// The doc comment is `free`, so that its width and height do not affect the layout of the syntax
/// around it. Hence, the syntax after it must start on a new line.
pub fn fmt_doc_comment_with(
    m: &mut FmtM<'_>,
    verbatim: bool,
    opener: &str,
    closer: &str,
    stx: Syntax,
) -> R<TaggedDoc> {
    let Some(range) = p::syntax_range(&stx) else {
        return Err(malformed_input_syntax(
            stx,
            "missing range on comment syntax",
        ));
    };
    let (start, stop) = (range_start(&range), range_stop(&range));
    let body = {
        let source = m.ctx().text().source();
        let source = source.as_str();
        if !source.is_char_boundary(start) {
            return Err(malformed_input_syntax(
                stx,
                "malformed start position on comment syntax",
            ));
        }
        if !source.is_char_boundary(stop) {
            return Err(malformed_input_syntax(
                stx,
                "malformed stop position on comment syntax",
            ));
        }
        if start <= stop {
            source[start..stop].to_string()
        } else {
            String::new()
        }
    };
    let s = p::untagged_text(opener);
    let c = if verbatim {
        let inner = body.strip_prefix(opener).unwrap_or(&body);
        let inner = inner.strip_suffix(closer).unwrap_or(inner);
        let inner =
            inner.trim_matches(slean_init::core_data::init::data::char::basic::char_is_whitespace);
        let lines: Vec<FmtDoc> = inner
            .split('\n')
            .map(|line| doc_text(LString::new(line)))
            .collect();
        // Without indentation, so that each line keeps exactly its own.
        p::untagged(doc_unindented(
            false,
            doc_join_using(&doc_hard_nl(), &lines),
        ))
    } else {
        let line_info = get_line_info_bang(m, start);
        let line_start = line_info.start_pos().byte_idx().to_u64().unwrap_or(0) as usize;
        let pos_in_line = start.saturating_sub(line_start);
        let start_column_offset = line_info
            .line()
            .as_str()
            .char_indices()
            .take_while(|(i, _)| *i < pos_in_line)
            .count();
        let content = normalize_comment_content(&body, opener, closer, start_column_offset, false);
        let content: Vec<TaggedDoc> = content.iter().map(|l| p::untagged_text(l)).collect();
        p::join_using(&p::hard_nl(), &content)
    };
    let e = p::untagged_text(closer);
    let r = p::free(l::horizontal_or_vertical(&[s, c, e], true));
    // Tagged as text, so that no comment is inserted into the lines of the doc comment.
    let tagged = p::tagged_text(m, r.doc().clone(), &stx);
    Ok(TaggedDoc::mk(tagged.doc().clone(), r.meta_data().clone()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.docComment",
    decl = "Lean.Fmt.fmtDocComment",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:859"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDocComment", boxed)]
pub fn fmt_doc_comment(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        fmt_doc_comment_with(m, false, "/--", "-/", stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.attrKind",
    decl = "Lean.Fmt.fmtAttrKind",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:862"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAttrKind", boxed)]
pub fn fmt_attr_kind(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ATTR_KIND.get()))?;
        let kind = arg(&stx, 0);
        let tk = if is_none(&kind) {
            None
        } else {
            check(matches_null(&kind, 1))?;
            let k = arg(&kind, 0);
            check(is_of_kind(&k, K_SCOPED.get()) || is_of_kind(&k, K_LOCAL.get()))?;
            Some(arg(&k, 0))
        };
        fmt_opt(m, tk)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.attrInstance",
    decl = "Lean.Fmt.fmtAttrInstance",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:868"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAttrInstance", boxed)]
pub fn fmt_attr_instance(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ATTR_INSTANCE.get()))?;
        let kind = arg_of(&stx, 0, K_ATTR_KIND.get())?;
        let kind = fmt(m, kind)?;
        let attr = fmt(m, arg(&stx, 1))?;
        Ok(p::nested(p::combine(vec![
            Component::with_sep_after(Some(kind), Sep::plain(p::space())),
            Component::some(attr),
        ])))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.attributes",
    decl = "Lean.Fmt.fmtAttributes",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:876"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAttributes", boxed)]
pub fn fmt_attributes(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ATTRIBUTES.get()))?;
        let attr_lb_tk = fmt(m, arg(&stx, 0))?;
        let attr_instances = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let attr_rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::collection(
            attr_lb_tk,
            ",",
            attr_instances,
            attr_rb_tk,
            l::ArrayLitFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Termination.terminationBy?",
    decl = "Lean.Fmt.fmtTerminationBy?",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:885"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTerminationBy?", boxed)]
pub fn fmt_termination_by_q(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Termination.terminationBy",
    decl = "Lean.Fmt.fmtTerminationBy",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:888"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTerminationBy", boxed)]
pub fn fmt_termination_by(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERMINATION_BY.get()))?;
        let structural_tk = opt_of(&stx, 1, None)?;
        let (ids, arrow_tk) = match opt_group(&stx, 2, 2)? {
            Some(g) => (Some(args(&arg(&g, 0))), Some(arg(&g, 1))),
            None => (None, None),
        };
        let termination_by_tk = fmt(m, arg(&stx, 0))?;
        let structural_tk = fmt_opt(m, structural_tk)?;
        let tks = l::spaced_atomic(&[termination_by_tk, structural_tk]);
        let ids = fmt_array(m, ids.as_deref().unwrap_or(&[]))?;
        let mut signature = vec![tks];
        signature.extend(ids);
        let signature = pseudo_app(&signature);
        let arrow_tk = fmt_opt(m, arrow_tk)?;
        let measure = fmt(m, arg(&stx, 3))?;
        Ok(l::assignment_declaration(
            signature, arrow_tk, measure, false,
        ))
    })
}

/// `kw $[monotonicity%$monotonicityTk? $proof?:term]?`
fn fixpoint(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let (monotonicity_tk, proof) = match opt_group(stx, 1, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    };
    let fixpoint_tk = fmt(m, arg(stx, 0))?;
    let monotonicity = fmt_opt(m, monotonicity_tk)?;
    let kws = l::spaced_atomic(&[fixpoint_tk, monotonicity]);
    let proof = fmt_opt(m, proof)?;
    Ok(pseudo_app(&[kws, proof]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Termination.partialFixpoint",
    decl = "Lean.Fmt.fmtPartialFixpoint",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:903"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPartialFixpoint", boxed)]
pub fn fmt_partial_fixpoint(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PARTIAL_FIXPOINT.get()))?;
        fixpoint(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Termination.coinductiveFixpoint",
    decl = "Lean.Fmt.fmtCoinductiveFixpoint",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:914"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCoinductiveFixpoint", boxed)]
pub fn fmt_coinductive_fixpoint(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_COINDUCTIVE_FIXPOINT.get()))?;
        fixpoint(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Termination.inductiveFixpoint",
    decl = "Lean.Fmt.fmtInductiveFixpoint",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:926"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInductiveFixpoint", boxed)]
pub fn fmt_inductive_fixpoint(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INDUCTIVE_FIXPOINT.get()))?;
        fixpoint(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Termination.suffix",
    decl = "Lean.Fmt.fmtTerminationSuffix",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:937"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTerminationSuffix", boxed)]
pub fn fmt_termination_suffix(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SUFFIX.get()))?;
        let termination_by = opt_of(&stx, 0, None)?;
        let (decreasing_by_tk, decreasing_by_tactic_seq) =
            match opt_of(&stx, 1, Some(K_DECREASING_BY.get()))? {
                Some(d) => {
                    let seq = arg_of(&d, 1, K_TACTIC_SEQ.get())?;
                    (Some(arg(&d, 0)), Some(seq))
                }
                None => (None, None),
            };
        let termination_by = fmt_opt(m, termination_by)?;
        let decreasing_by = fmt_opt(m, decreasing_by_tk)?;
        let decreasing_by_tactic_seq = fmt_opt(m, decreasing_by_tactic_seq)?;
        let decreasing_by = l::keyword_prefixed_seq(
            decreasing_by,
            decreasing_by_tactic_seq,
            l::KeywordPrefixedSeqFormat::NonSticky,
        );
        Ok(l::lines(&[termination_by, decreasing_by]))
    })
}

/// `_` (a `hole`), an identifier or a `hygieneInfo`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letId",
    decl = "Lean.Fmt.fmtLetId",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:949"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetId", boxed)]
pub fn fmt_let_id(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_ID.get()))?;
        let id = arg(&stx, 0);
        if is_of_kind(&id, K_HOLE.get()) {
            return fmt(m, arg(&id, 0));
        }
        check(is_of_kind(&id, K_IDENT.get()) || is_of_kind(&id, K_HYGIENE_INFO.get()))?;
        fmt(m, id)
    })
}

/// `convertLetIdBinders`: an identifier, a hole or a bracketed binder, each kept as it is (the
/// compiled conversion is the identity).
pub fn convert_let_id_binders(binders: &[Syntax]) -> Vec<Syntax> {
    binders.to_vec()
}

/// `convertBracketedBinders`: each bracketed binder kept as it is (the compiled conversion is the
/// identity).
pub fn convert_bracketed_binders(binders: &[Syntax]) -> Vec<Syntax> {
    binders.to_vec()
}

/// The signature of a `letIdDecl` or `letEqnsDecl`: `letId binders* $[: type]?`.
fn let_id_signature(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let let_id = arg_of(stx, 0, K_LET_ID.get())?;
    let (type_ascription_tk, type_) = opt_type_spec(stx, 2)?;
    let binders = convert_let_id_binders(&args(&arg(stx, 1)));
    fmt_local_signature(m, let_id, &binders, type_ascription_tk, type_)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letIdDecl",
    decl = "Lean.Fmt.fmtLetIdDecl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:968"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetIdDecl", boxed)]
pub fn fmt_let_id_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_ID_DECL.get()))?;
        let signature = let_id_signature(m, &stx)?;
        let colon_eq_tk = fmt(m, arg(&stx, 3))?;
        let body = fmt(m, arg(&stx, 4))?;
        Ok(l::assignment_declaration(
            signature,
            colon_eq_tk,
            body,
            false,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letEqnsDecl",
    decl = "Lean.Fmt.fmtLetEqnsDecl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:980"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetEqnsDecl", boxed)]
pub fn fmt_let_eqns_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_EQNS_DECL.get()))?;
        check(is_of_kind(&arg(&stx, 3), K_MATCH_ALTS.get()))?;
        let signature = let_id_signature(m, &stx)?;
        let match_alts = fmt(m, arg(&stx, 3))?;
        Ok(l::match_declaration(signature, match_alts))
    })
}

/// `fmtPatSignature`: `pat $[: type]?`.
pub fn fmt_pat_signature(
    m: &mut FmtM<'_>,
    pat: Syntax,
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let pat = fmt(m, pat)?;
    let type_ascription_tk = fmt_opt(m, type_ascription_tk_q)?;
    let type_ = fmt_opt(m, type_q)?;
    Ok(l::local_signature(&[pat], &[], type_ascription_tk, type_))
}

/// The pattern is followed by an empty node (`pushNone`).
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letPatDecl",
    decl = "Lean.Fmt.fmtLetPatDecl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1001"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetPatDecl", boxed)]
pub fn fmt_let_pat_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_PAT_DECL.get()))?;
        check(matches_null(&arg(&stx, 1), 0))?;
        let (type_ascription_tk, type_) = opt_type_spec(&stx, 2)?;
        let signature = fmt_pat_signature(m, arg(&stx, 0), type_ascription_tk, type_)?;
        let colon_eq_tk = fmt(m, arg(&stx, 3))?;
        let body = fmt(m, arg(&stx, 4))?;
        Ok(l::assignment_declaration(
            signature,
            colon_eq_tk,
            body,
            false,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letDecl",
    decl = "Lean.Fmt.fmtLetDecl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1010"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetDecl", boxed)]
pub fn fmt_let_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_DECL.get()))?;
        let decl = arg(&stx, 0);
        check(
            is_of_kind(&decl, K_LET_ID_DECL.get())
                || is_of_kind(&decl, K_LET_EQNS_DECL.get())
                || is_of_kind(&decl, K_LET_PAT_DECL.get()),
        )?;
        fmt(m, decl)
    })
}

/// This feature is not implemented in the elaborator yet since it is not finalized, so it is
/// raw-formatted for now.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.whereFinallySubsection",
    decl = "Lean.Fmt.fmtWhereFinallySubsection",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1019"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWhereFinallySubsection", boxed)]
pub fn fmt_where_finally_subsection(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_raw(m, false, stx))
}

/// The tactic sequence is the single element of argument 1.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.whereFinally",
    decl = "Lean.Fmt.fmtWhereFinally",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1022"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWhereFinally", boxed)]
pub fn fmt_where_finally(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WHERE_FINALLY.get()))?;
        let seq = arg(&stx, 1);
        check(matches_null(&seq, 1))?;
        let tactic_seq = arg_of(&seq, 0, K_TACTIC_SEQ.get())?;
        let finally_tk = fmt(m, arg(&stx, 0))?;
        let tactic_seq = fmt(m, tactic_seq)?;
        let where_finally_alts = fmt_array(m, &args(&arg(&stx, 2)))?;
        let has_where_finally_alts = !where_finally_alts.is_empty();
        let where_finally_alts = l::lines(&where_finally_alts);
        let main_finally =
            l::keyword_prefixed_seq(finally_tk, tactic_seq, l::KeywordPrefixedSeqFormat::Sticky);
        if !has_where_finally_alts {
            return Ok(main_finally);
        }
        // This formatting is really ugly, but this is because the syntax itself is really ugly.
        Ok(p::combine(vec![
            Component::with_sep_after(
                Some(p::hard_nested(main_finally)),
                Sep::wrapped(p::hard_nl(), p::nested),
            ),
            Component::some(where_finally_alts),
        ]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.whereDecls",
    decl = "Lean.Fmt.fmtWhereDecls",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1042"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWhereDecls", boxed)]
pub fn fmt_where_decls(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WHERE_DECLS.get()))?;
        let where_finally = opt_of(&stx, 2, Some(K_WHERE_FINALLY.get()))?;
        let where_tk = arg(&stx, 0);
        let decls_and_seps = args(&arg(&stx, 1));
        let where_tk_trailing =
            fmt_trailing_with_retained_newlines_and_comments(m, &where_tk, true)?;
        let decls_trailing = fmt_trailing_with_retained_newlines_and_comments(
            m,
            &slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(
                decls_and_seps.clone(),
            )),
            true,
        )?;
        let where_tk = fmt(m, where_tk)?;
        let decls: Vec<Syntax> = decls_and_seps.iter().step_by(2).cloned().collect();
        let where_finally = fmt_opt(m, where_finally)?;
        if decls.is_empty() {
            return Ok(l::spaced_atomic(&[where_tk, where_finally]));
        }
        let decls = fmt_array_with_retained_intermediate_newlines_and_comments_with(
            m,
            |m, decl| {
                fmt_with(
                    m,
                    &|m, decl| fmt_let_rec_decl(m, false, decl),
                    N_FMT_LET_REC_DECL.get().clone(),
                    decl,
                )
            },
            &decls,
        )?;
        let where_decls = p::nested(l::retained_whitespace(&[
            where_tk,
            where_tk_trailing,
            decls,
        ]));
        Ok(l::retained_whitespace(&[
            where_decls,
            decls_trailing,
            where_finally,
        ]))
    })
}

/// `isComplexAlt`: whether an alternative of the `matchAlt` has several patterns.
pub fn is_complex_alt(stx: &Syntax) -> R<bool> {
    check(is_of_kind(stx, K_MATCH_ALT.get()))?;
    Ok(args(&arg(stx, 1)).iter().any(|pats| num_args(pats) > 1))
}

/// `fmtMatchAlt`: the quotation does not retain the `|` separators, so the syntax is
/// deconstructed manually.
pub fn fmt_match_alt(m: &mut FmtM<'_>, stx: Syntax) -> R<l::Alt> {
    check(is_of_kind(&stx, K_MATCH_ALT.get()))?;
    let is_complex_alt = is_complex_alt(&stx)?;
    let initial_alt_tk = fmt(m, arg(&stx, 0))?;
    let mut patss = Vec::new();
    for (i, pats_or_sep) in args(&arg(&stx, 1)).into_iter().enumerate() {
        if i % 2 == 0 {
            let pats = SepArray::new(fmt_array(m, &args(&pats_or_sep))?);
            patss.push(l::sep_fill(",", pats));
        } else {
            patss.push(fmt(m, pats_or_sep)?);
        }
    }
    let patss = join_alt_pats(initial_alt_tk, SepArray::new(patss));
    let arrow_tk = fmt(m, arg(&stx, 2))?;
    let rhs = fmt(m, arg(&stx, 3))?;
    Ok(l::alt(&patss, arrow_tk, rhs, is_complex_alt))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.matchAlts",
    decl = "Lean.Fmt.fmtMatchAlts",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1089"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMatchAlts", boxed)]
pub fn fmt_match_alts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MATCH_ALTS.get()))?;
        let mut match_alts = Vec::new();
        for alt in args(&arg(&stx, 0)) {
            match_alts.push(fmt_match_alt(m, alt)?);
        }
        Ok(l::alts(&match_alts, true))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.structInstFieldDef",
    decl = "Lean.Fmt.fmtStructInstFieldDef",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1096"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInstFieldDef", boxed)]
pub fn fmt_struct_inst_field_def(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_INST_FIELD_DEF.get()))?;
        let private_tk = opt_of(&stx, 1, None)?;
        let colon_eq_tk = fmt(m, arg(&stx, 0))?;
        let private_tk = fmt_opt(m, private_tk)?;
        let separator = l::spaced_atomic(&[colon_eq_tk, private_tk]);
        let body = fmt(m, arg(&stx, 2))?;
        Ok(mk_struct_inst_field_decl(move |signature| {
            l::assignment_declaration(signature, separator.clone(), body.clone(), false)
        }))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.structInstFieldEqns",
    decl = "Lean.Fmt.fmtStructInstFieldEqns",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1107"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInstFieldEqns", boxed)]
pub fn fmt_struct_inst_field_eqns(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_INST_FIELD_EQNS.get()))?;
        let private_tk = opt_of(&stx, 0, None)?;
        let match_alts = arg_of(&stx, 1, K_MATCH_ALTS.get())?;
        let private_tk = fmt_opt(m, private_tk)?;
        let match_alts = fmt(m, match_alts)?;
        Ok(mk_struct_inst_field_decl(move |signature| {
            let signature = l::spaced_atomic(&[signature, private_tk.clone()]);
            l::match_declaration(signature, match_alts.clone())
        }))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.optEllipsis",
    decl = "Lean.Fmt.fmtOptEllipsis",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1117"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOptEllipsis", boxed)]
pub fn fmt_opt_ellipsis(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

/// `fmtSetNotationLike`: `{elems,*}` as an array literal.
pub fn fmt_set_notation_like(
    m: &mut FmtM<'_>,
    lb_tk: Syntax,
    elems: &[Syntax],
    rb_tk: Syntax,
) -> R<TaggedDoc> {
    fmt_array_lit(m, lb_tk, elems, rb_tk)
}

/// Alternative 1 of `fmtStructInst`: `{ x, y }`, fields that are only `structInstLVal`s, without
/// `with`, `..` or type ascription.
fn is_abbreviated_struct_inst(stx: &Syntax) -> bool {
    if !matches_null(&arg(stx, 1), 0) {
        return false;
    }
    let fields = arg(stx, 2);
    if !is_of_kind(&fields, K_STRUCT_INST_FIELDS.get()) {
        return false;
    }
    let only_l_vals = args(&arg(&fields, 0)).iter().step_by(2).all(|field| {
        is_of_kind(field, K_STRUCT_INST_FIELD.get())
            && is_of_kind(&arg(field, 0), K_STRUCT_INST_L_VAL.get())
            && matches_null(&arg(field, 1), 0)
    });
    let opt_ellipsis = arg(stx, 3);
    only_l_vals
        && is_of_kind(&opt_ellipsis, K_OPT_ELLIPSIS.get())
        && matches_null(&arg(&opt_ellipsis, 0), 0)
        && matches_null(&arg(stx, 4), 0)
}

/// The bracket format of structure instances.
fn struct_inst_bracket_format() -> l::BracketFormat {
    l::BracketFormat::Sparse {
        sep: p::nl(),
        unindented_rb: true,
        stickyness_kind: StickynessKind::PreferSticky,
    }
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.structInst",
    decl = "Lean.Fmt.fmtStructInst",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1124"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInst", boxed)]
pub fn fmt_struct_inst(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_INST.get()))?;
        if is_abbreviated_struct_inst(&stx) {
            let lb_tk = fmt(m, arg(&stx, 0))?;
            let fields = fmt_sep_array(m, &args(&arg(&arg(&stx, 2), 0)))?;
            let rb_tk = fmt(m, arg(&stx, 5))?;
            let format = l::SepArrayFormat::JoinUsingSep {
                after_elem: None,
                after_sep: Some(p::nl()),
                trailing_sep: l::TrailingSep::ExcludeTrailingSep,
            };
            let fields = l::sep_array(",", fields, &format);
            return Ok(l::bracketed(
                lb_tk,
                fields,
                rb_tk,
                struct_inst_bracket_format(),
            ));
        }
        let (modified_structures, with_tk) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(args(&arg(&g, 0))), Some(arg(&g, 1))),
            None => (None, None),
        };
        let fields_stx = arg_of(&stx, 2, K_STRUCT_INST_FIELDS.get())?;
        let opt_ellipsis = arg_of(&stx, 3, K_OPT_ELLIPSIS.get())?;
        let (type_ascription_tk, type_) = match opt_group(&stx, 4, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let modified_structures = fmt_tsep_array(m, modified_structures.as_deref().unwrap_or(&[]))?;
        let with_tk = fmt_opt(m, with_tk)?;
        let type_ascription_tk = fmt_opt(m, type_ascription_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let rb_tk = fmt(m, arg(&stx, 5))?;
        let elems_and_seps = args(&arg(&fields_stx, 0));
        let mut fields = Vec::with_capacity(elems_and_seps.len());
        for (i, elem_or_sep) in elems_and_seps.iter().enumerate() {
            if i % 2 == 0 {
                fields.push(fmt(m, elem_or_sep.clone())?);
            } else if i < elems_and_seps.len() - 1 {
                // Hack: the separator is deliberately not tagged, so that `Layouts.bracketed`
                // decides whether to flatten the whole structure instance, and comments are not
                // associated with the newline instead of a proper token.
                fields.push(p::newline(", "));
            } else {
                fields.push(p::empty());
            }
        }
        let opt_ellipsis = fmt(m, opt_ellipsis)?;
        if !p::is_always_empty(&opt_ellipsis) {
            if !fields.is_empty() {
                fields.push(p::newline(", "));
            }
            fields.push(opt_ellipsis);
        }
        let modified_structures = l::sep_horizontal_or_vertical(",", modified_structures, true);
        let with_signature = l::spaced_atomic(&[modified_structures, with_tk]);
        let type_signature = l::prefix_operator(
            type_ascription_tk,
            type_,
            l::PrefixOperatorFormat::WithSpacing,
        );
        let body = p::combine(vec![
            Component::with_sep_after(Some(with_signature), Sep::plain(p::nl())),
            Component::with_sep_after(
                Some(p::with_position(p::join(&fields))),
                Sep::plain(p::nl()),
            ),
            Component::some(type_signature),
        ]);
        Ok(l::bracketed(
            lb_tk,
            body,
            rb_tk,
            struct_inst_bracket_format(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.inferInstanceAs",
    decl = "Lean.Fmt.fmtInferInstanceAs",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1185"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInferInstanceAs", boxed)]
pub fn fmt_infer_instance_as(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let n = num_args(stx);
        check(n == 2 || n == 3)?;
        let infer_instance_as_tk = p::get_stx_arg_bang(stx, 0)?;
        let (pipe_tk, type_) = if n == 2 {
            (None, p::get_stx_arg_bang(stx, 1)?)
        } else {
            (
                Some(p::get_stx_arg_bang(stx, 1)?),
                p::get_stx_arg_bang(stx, 2)?,
            )
        };
        let infer_instance_as_tk = fmt(m, infer_instance_as_tk)?;
        let pipe_tk = fmt_opt(m, pipe_tk)?;
        let type_ = fmt(m, type_)?;
        Ok(l::pipe_operator(&[infer_instance_as_tk, pipe_tk, type_]))
    })
}

/// `fmtAppLike` of the arguments of `stx` at `indices`.
fn app_like_of_args(m: &mut FmtM<'_>, stx: &Syntax, indices: &[usize]) -> R<TaggedDoc> {
    let terms: Vec<Syntax> = indices.iter().map(|&i| arg(stx, i)).collect();
    fmt_app_like(m, &terms)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.privateDecl",
    decl = "Lean.Fmt.fmtPrivateDecl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1200"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrivateDecl", boxed)]
pub fn fmt_private_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRIVATE_DECL.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.sorry",
    decl = "Lean.Fmt.fmtSorry",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1206"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSorry", boxed)]
pub fn fmt_sorry(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.unreachable",
    decl = "Lean.Fmt.fmtUnreachable",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1209"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnreachable", boxed)]
pub fn fmt_unreachable(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.nofun",
    decl = "Lean.Fmt.fmtNofun",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1212"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNofun", boxed)]
pub fn fmt_nofun(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.declName",
    decl = "Lean.Fmt.fmtDeclName",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1215"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclName", boxed)]
pub fn fmt_decl_name(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.structInstDefault",
    decl = "Lean.Fmt.fmtStructInstDefault",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1218"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInstDefault", boxed)]
pub fn fmt_struct_inst_default(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.doubleQuotedName",
    decl = "Lean.Fmt.fmtDoubleQuotedName",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1221"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoubleQuotedName", boxed)]
pub fn fmt_double_quoted_name(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let backtick1 = fmt(m, p::get_stx_arg_bang(stx, 0)?)?;
        let backtick2 = fmt(m, p::get_stx_arg_bang(stx, 1)?)?;
        let id = fmt(m, p::get_stx_arg_bang(stx, 2)?)?;
        Ok(l::atomic(&[backtick1, backtick2, id]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.completion",
    decl = "Lean.Fmt.fmtCompletion",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1228"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCompletion", boxed)]
pub fn fmt_completion(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_COMPLETION.get()))?;
        let lhs = fmt(m, p::get_stx_arg_bang(&stx, 0)?)?;
        let dot_tk = fmt(m, p::get_stx_arg_bang(&stx, 1)?)?;
        Ok(p::mk_self_delimited(l::atomic(&[lhs, dot_tk]), false))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.pipeCompletion",
    decl = "Lean.Fmt.fmtPipeCompletion",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1236"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPipeCompletion", boxed)]
pub fn fmt_pipe_completion(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PIPE_COMPLETION.get()))?;
        let lhs = fmt(m, p::get_stx_arg_bang(&stx, 0)?)?;
        let pipe_tk = fmt(m, p::get_stx_arg_bang(&stx, 1)?)?;
        Ok(l::spaced_atomic(&[lhs, pipe_tk]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.unsafe",
    decl = "Lean.Fmt.fmtUnsafeTerm",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1244"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnsafeTerm", boxed)]
pub fn fmt_unsafe_term(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNSAFE.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.panic",
    decl = "Lean.Fmt.fmtPanic",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1249"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPanic", boxed)]
pub fn fmt_panic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PANIC.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.noindex",
    decl = "Lean.Fmt.fmtNoindex",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1254"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNoindex", boxed)]
pub fn fmt_noindex(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NOINDEX.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

/// `kw%%$kwTk $f:ident $a:term $b:term` as an application.
fn binop_like(m: &mut FmtM<'_>, stx: &Syntax, kind: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, kind))?;
    check(is_of_kind(&arg(stx, 1), K_IDENT.get()))?;
    app_like_of_args(m, stx, &[0, 1, 2, 3])
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.binop",
    decl = "Lean.Fmt.fmtBinop",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1259"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinop", boxed)]
pub fn fmt_binop(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binop_like(m, &stx, K_BINOP.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.binop_lazy",
    decl = "Lean.Fmt.fmtBinopLazy",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1264"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinopLazy", boxed)]
pub fn fmt_binop_lazy(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binop_like(m, &stx, K_BINOP_LAZY.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.binrel",
    decl = "Lean.Fmt.fmtBinrel",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1270"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinrel", boxed)]
pub fn fmt_binrel(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binop_like(m, &stx, K_BINREL.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.binrel_no_prop",
    decl = "Lean.Fmt.fmtBinrelNoProp",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1276"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinrelNoProp", boxed)]
pub fn fmt_binrel_no_prop(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binop_like(m, &stx, K_BINREL_NO_PROP.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.leftact",
    decl = "Lean.Fmt.fmtLeftact",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1282"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLeftact", boxed)]
pub fn fmt_leftact(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binop_like(m, &stx, K_LEFTACT.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.rightact",
    decl = "Lean.Fmt.fmtRightact",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1288"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRightact", boxed)]
pub fn fmt_rightact(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binop_like(m, &stx, K_RIGHTACT.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.unop",
    decl = "Lean.Fmt.fmtUnop",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1294"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnop", boxed)]
pub fn fmt_unop(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNOP.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        app_like_of_args(m, &stx, &[0, 1, 2])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.forInMacro",
    decl = "Lean.Fmt.fmtForInMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1299"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtForInMacro", boxed)]
pub fn fmt_for_in_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FOR_IN_MACRO.get()))?;
        app_like_of_args(m, &stx, &[0, 1, 2, 3])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.forInMacro'",
    decl = "Lean.Fmt.fmtForInMacro'",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1305"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtForInMacro'", boxed)]
pub fn fmt_for_in_macro_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FOR_IN_MACRO_PRIME.get()))?;
        app_like_of_args(m, &stx, &[0, 1, 2, 3])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.typeOf",
    decl = "Lean.Fmt.fmtTypeOf",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1311"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTypeOf", boxed)]
pub fn fmt_type_of(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TYPE_OF.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.ensureTypeOf",
    decl = "Lean.Fmt.fmtEnsureTypeOf",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1316"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEnsureTypeOf", boxed)]
pub fn fmt_ensure_type_of(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENSURE_TYPE_OF.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_STR.get()))?;
        app_like_of_args(m, &stx, &[0, 1, 2, 3])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.ensureExpectedType",
    decl = "Lean.Fmt.fmtEnsureExpectedType",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1322"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEnsureExpectedType", boxed)]
pub fn fmt_ensure_expected_type(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENSURE_EXPECTED_TYPE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_STR.get()))?;
        app_like_of_args(m, &stx, &[0, 1, 2])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.noImplicitLambda",
    decl = "Lean.Fmt.fmtNoImplicitLambda",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1328"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNoImplicitLambda", boxed)]
pub fn fmt_no_implicit_lambda(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NO_IMPLICIT_LAMBDA.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.valueOf",
    decl = "Lean.Fmt.fmtValueOf",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1334"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtValueOf", boxed)]
pub fn fmt_value_of(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VALUE_OF.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.showTermElabImpl",
    decl = "Lean.Fmt.fmtShowTermElabImpl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1339"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtShowTermElabImpl", boxed)]
pub fn fmt_show_term_elab_impl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_TERM_ELAB_IMPL.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.defaultOrOfNonempty",
    decl = "Lean.Fmt.fmtDefaultOrOfNonempty",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1345"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDefaultOrOfNonempty", boxed)]
pub fn fmt_default_or_of_nonempty(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEFAULT_OR_OF_NONEMPTY.get()))?;
        let unsafe_tk = opt_of(&stx, 1, None)?;
        let default_or_tk = fmt(m, arg(&stx, 0))?;
        let unsafe_tk = fmt_opt(m, unsafe_tk)?;
        Ok(l::spaced_atomic(&[default_or_tk, unsafe_tk]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.noErrorIfUnused",
    decl = "Lean.Fmt.fmtNoErrorIfUnused",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1354"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNoErrorIfUnused", boxed)]
pub fn fmt_no_error_if_unused(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NO_ERROR_IF_UNUSED.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.contractEPosts",
    decl = "Lean.Fmt.fmtContractEPosts",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1360"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtContractEPosts", boxed)]
pub fn fmt_contract_e_posts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONTRACT_E_POSTS.get()))?;
        app_like_of_args(m, &stx, &[0, 1])
    })
}

/// `kw $name:ident $msg`: the name is an `identWithPartialTrailingDot`, whose trailing dot
/// (argument 2) must be absent.
fn named_error_like(m: &mut FmtM<'_>, stx: &Syntax, kind: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, kind))?;
    check(is_of_kind(&arg(stx, 1), K_IDENT.get()))?;
    check(matches_null(&arg(stx, 2), 0))?;
    app_like_of_args(m, stx, &[0, 1, 3])
}

/// `kw $ref:term $name:ident $msg`: the name is an `identWithPartialTrailingDot`, whose trailing
/// dot (argument 3) must be absent.
fn named_error_at_like(m: &mut FmtM<'_>, stx: &Syntax, kind: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, kind))?;
    check(is_of_kind(&arg(stx, 2), K_IDENT.get()))?;
    check(matches_null(&arg(stx, 3), 0))?;
    app_like_of_args(m, stx, &[0, 1, 2, 4])
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.throwNamedErrorMacro",
    decl = "Lean.Fmt.fmtThrowNamedErrorMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1366"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtThrowNamedErrorMacro", boxed)]
pub fn fmt_throw_named_error_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        named_error_like(m, &stx, K_THROW_NAMED_ERROR_MACRO.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.throwNamedErrorAtMacro",
    decl = "Lean.Fmt.fmtThrowNamedErrorAtMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1372"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtThrowNamedErrorAtMacro", boxed)]
pub fn fmt_throw_named_error_at_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        named_error_at_like(m, &stx, K_THROW_NAMED_ERROR_AT_MACRO.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.logNamedErrorMacro",
    decl = "Lean.Fmt.fmtLogNamedErrorMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1378"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLogNamedErrorMacro", boxed)]
pub fn fmt_log_named_error_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        named_error_like(m, &stx, K_LOG_NAMED_ERROR_MACRO.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.logNamedErrorAtMacro",
    decl = "Lean.Fmt.fmtLogNamedErrorAtMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1384"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLogNamedErrorAtMacro", boxed)]
pub fn fmt_log_named_error_at_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        named_error_at_like(m, &stx, K_LOG_NAMED_ERROR_AT_MACRO.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.logNamedWarningMacro",
    decl = "Lean.Fmt.fmtLogNamedWarningMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1390"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLogNamedWarningMacro", boxed)]
pub fn fmt_log_named_warning_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        named_error_like(m, &stx, K_LOG_NAMED_WARNING_MACRO.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.logNamedWarningAtMacro",
    decl = "Lean.Fmt.fmtLogNamedWarningAtMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1396"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLogNamedWarningAtMacro", boxed)]
pub fn fmt_log_named_warning_at_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        named_error_at_like(m, &stx, K_LOG_NAMED_WARNING_AT_MACRO.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.inaccessible",
    decl = "Lean.Fmt.fmtInaccessible",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1402"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInaccessible", boxed)]
pub fn fmt_inaccessible(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INACCESSIBLE.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::bracketed(lb_tk, t, rb_tk, l::BracketFormat::dense()))
    })
}

/// `kw $arg ;%$semicolonTk $body:term`: the instruction `kw arg` before the body.
fn keyword_instruction(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let components = [arg(stx, 0), arg(stx, 1)];
    let instruction = pseudo_app(&fmt_array(m, &components)?);
    fmt_term_instruction(m, instruction, &components, Some(arg(stx, 2)), arg(stx, 3))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.dbgTrace",
    decl = "Lean.Fmt.fmtDbgTrace",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1411"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDbgTrace", boxed)]
pub fn fmt_dbg_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DBG_TRACE.get()))?;
        keyword_instruction(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.assert",
    decl = "Lean.Fmt.fmtAssert",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1419"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAssert", boxed)]
pub fn fmt_assert(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ASSERT.get()))?;
        keyword_instruction(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.debugAssert",
    decl = "Lean.Fmt.fmtDebugAssert",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1427"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDebugAssert", boxed)]
pub fn fmt_debug_assert(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEBUG_ASSERT.get()))?;
        keyword_instruction(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.clear",
    decl = "Lean.Fmt.fmtClear",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1436"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClear", boxed)]
pub fn fmt_clear(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLEAR.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_instruction(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.nomatch",
    decl = "Lean.Fmt.fmtNomatch",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1444"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNomatch", boxed)]
pub fn fmt_nomatch(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NOMATCH.get()))?;
        let nomatch_tk = fmt(m, arg(&stx, 0))?;
        let terms = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        Ok(l::keyword_prefixed_sep_fill(
            nomatch_tk,
            ",",
            terms,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.stateRefT",
    decl = "Lean.Fmt.fmtStateRefT",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1452"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStateRefT", boxed)]
pub fn fmt_state_ref_t(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STATE_REF_T.get()))?;
        let last = arg(&stx, 2);
        if !is_of_kind(&last, K_MACRO_DOLLAR_ARG.get()) {
            return app_like_of_args(m, &stx, &[0, 1, 2]);
        }
        let lhs = app_like_of_args(m, &stx, &[0, 1])?;
        let dollar_tk = fmt(m, p::get_stx_arg_bang(&last, 0)?)?;
        let rhs = fmt(m, p::get_stx_arg_bang(&last, 1)?)?;
        Ok(l::pipe_operator(&[lhs, dollar_tk, rhs]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letMVar",
    decl = "Lean.Fmt.fmtLetMVar",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1464"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetMVar", boxed)]
pub fn fmt_let_m_var(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_M_VAR.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_IDENT.get()))?;
        let components: Vec<Syntax> = (0..5).map(|i| arg(&stx, i)).collect();
        let let_m_var_tk = fmt(m, arg(&stx, 0))?;
        let question_tk = fmt(m, arg(&stx, 1))?;
        let id = fmt(m, arg(&stx, 2))?;
        let lhs = l::atomic(&[question_tk, id]);
        let colon_eq_tk = fmt(m, arg(&stx, 3))?;
        let value = fmt(m, arg(&stx, 4))?;
        let decl = l::assignment_declaration(lhs, colon_eq_tk, value, false);
        let full_decl = l::let_decl(let_m_var_tk, p::empty(), decl, l::LetTermFormat::default());
        fmt_term_instruction(m, full_decl, &components, Some(arg(&stx, 5)), arg(&stx, 6))
    })
}

/// `fmtWaitIfMVarLike`: `kw ?id; body`.
pub fn fmt_wait_if_m_var_like(
    m: &mut FmtM<'_>,
    kw_tk: Syntax,
    question_tk: Syntax,
    id: Syntax,
    semicolon_tk: Syntax,
    body: Syntax,
) -> R<TaggedDoc> {
    let components = [kw_tk.clone(), question_tk.clone(), id.clone()];
    let kw_tk = fmt(m, kw_tk)?;
    let question_tk = fmt(m, question_tk)?;
    let id = fmt(m, id)?;
    let lhs = l::atomic(&[question_tk, id]);
    let instruction = pseudo_app(&[kw_tk, lhs]);
    fmt_term_instruction(m, instruction, &components, Some(semicolon_tk), body)
}

/// `kw%%$kwTk ?%$questionTk $id:ident ;%$semicolonTk $body:term`
fn wait_if_m_var(m: &mut FmtM<'_>, stx: &Syntax, kind: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, kind))?;
    check(is_of_kind(&arg(stx, 2), K_IDENT.get()))?;
    fmt_wait_if_m_var_like(
        m,
        arg(stx, 0),
        arg(stx, 1),
        arg(stx, 2),
        arg(stx, 3),
        arg(stx, 4),
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.waitIfTypeMVar",
    decl = "Lean.Fmt.fmtWaitIfTypeMVar",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1490"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWaitIfTypeMVar", boxed)]
pub fn fmt_wait_if_type_m_var(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        wait_if_m_var(m, &stx, K_WAIT_IF_TYPE_M_VAR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.waitIfTypeContainsMVar",
    decl = "Lean.Fmt.fmtWaitIfTypeContainsMVar",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1497"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWaitIfTypeContainsMVar", boxed)]
pub fn fmt_wait_if_type_contains_m_var(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        wait_if_m_var(m, &stx, K_WAIT_IF_TYPE_CONTAINS_M_VAR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.waitIfContainsMVar",
    decl = "Lean.Fmt.fmtWaitIfContainsMVar",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1504"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWaitIfContainsMVar", boxed)]
pub fn fmt_wait_if_contains_m_var(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        wait_if_m_var(m, &stx, K_WAIT_IF_CONTAINS_M_VAR.get())
    })
}

/// The token is `wait_for_expected_type%`, so the quotation `wait_for_expected_type%$kwTk $t:term`
/// parses `$kwTk $t` as an application: its compiled pattern wants argument 1 to be an
/// application of one argument, formatted as `kwTk t`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.waitForExpectedType",
    decl = "Lean.Fmt.fmtWaitForExpectedType",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1511"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWaitForExpectedType", boxed)]
pub fn fmt_wait_for_expected_type(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WAIT_FOR_EXPECTED_TYPE.get()))?;
        let app = arg_of(&stx, 1, K_APP.get())?;
        let app_args = arg(&app, 1);
        check(matches_null(&app_args, 1))?;
        fmt_app_like(m, &[arg(&app, 0), arg(&app_args, 0)])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.withDeclName",
    decl = "Lean.Fmt.fmtWithDeclName",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1518"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithDeclName", boxed)]
pub fn fmt_with_decl_name(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_DECL_NAME.get()))?;
        let question_tk = opt_of(&stx, 1, None)?;
        let id = arg_of(&stx, 2, K_IDENT.get())?;
        let with_decl_name_tk = fmt(m, arg(&stx, 0))?;
        let question_tk = fmt_opt(m, question_tk)?;
        let id = fmt(m, id)?;
        let e = fmt(m, arg(&stx, 3))?;
        let lhs = l::atomic(&[question_tk, id]);
        Ok(l::application(
            &[with_decl_name_tk, lhs, e],
            l::ApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.dynamicQuot",
    decl = "Lean.Fmt.fmtDynamicQuot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1530"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDynamicQuot", boxed)]
pub fn fmt_dynamic_quot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.quot",
    decl = "Lean.Fmt.fmtTacticQuot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1533"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticQuot", boxed)]
pub fn fmt_tactic_quot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.quotSeq",
    decl = "Lean.Fmt.fmtTacticQuotSeq",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1536"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticQuotSeq", boxed)]
pub fn fmt_tactic_quot_seq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

/// `$[: $prec]?` at argument `i`, as a group of two: its `:` and its precedence.
fn opt_prec(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    Ok(match opt_group(stx, i, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.leading_parser",
    decl = "Lean.Fmt.fmtLeadingParser",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1539"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLeadingParser", boxed)]
pub fn fmt_leading_parser(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LEADING_PARSER.get()))?;
        let (colon_tk, prec) = opt_prec(&stx, 1)?;
        let anon = opt_of(&stx, 2, Some(K_WITH_ANONYMOUS_ANTIQUOT.get()))?;
        let leading_parser_tk = fmt(m, arg(&stx, 0))?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let prec = fmt_opt(m, prec)?;
        let anon = fmt_opt(m, anon)?;
        let body = fmt(m, arg(&stx, 3))?;
        let with_prec = p::nested(l::atomic(&[leading_parser_tk, colon_tk, prec]));
        let lhs = pseudo_app(&[with_prec, anon]);
        Ok(l::application(
            &[lhs, body],
            l::ApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.trailing_parser",
    decl = "Lean.Fmt.fmtTrailingParser",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1554"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTrailingParser", boxed)]
pub fn fmt_trailing_parser(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRAILING_PARSER.get()))?;
        let (colon1_tk, prec1) = opt_prec(&stx, 1)?;
        let (colon2_tk, prec2) = opt_prec(&stx, 2)?;
        let trailing_parser_tk = fmt(m, arg(&stx, 0))?;
        let colon1_tk = fmt_opt(m, colon1_tk)?;
        let prec1 = fmt_opt(m, prec1)?;
        let colon2_tk = fmt_opt(m, colon2_tk)?;
        let prec2 = fmt_opt(m, prec2)?;
        let body = fmt(m, arg(&stx, 3))?;
        let with_precs = p::nested(l::atomic(&[
            trailing_parser_tk,
            colon1_tk,
            prec1,
            colon2_tk,
            prec2,
        ]));
        Ok(l::application(
            &[with_precs, body],
            l::ApplicationFormat::default(),
        ))
    })
}

/// `fmtOptConfig`: the configuration items.
pub fn fmt_opt_config(m: &mut FmtM<'_>, stx: Syntax) -> R<Vec<TaggedDoc>> {
    check(is_of_kind(&stx, K_OPT_CONFIG.get()))?;
    fmt_array(m, &args(&arg(&stx, 0)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.configItem",
    decl = "Lean.Fmt.fmtConfigItem",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1575"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConfigItem", boxed)]
pub fn fmt_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ITEM.get()))?;
        let item = arg(&stx, 0);
        check(
            is_of_kind(&item, K_POS_CONFIG_ITEM.get())
                || is_of_kind(&item, K_NEG_CONFIG_ITEM.get())
                || is_of_kind(&item, K_VAL_CONFIG_ITEM.get()),
        )?;
        fmt(m, item)
    })
}

/// `+id`/`-id`.
fn signed_config_item(m: &mut FmtM<'_>, stx: &Syntax, kind: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, kind))?;
    let id = arg_of(stx, 1, K_IDENT.get())?;
    let sign_tk = fmt(m, arg(stx, 0))?;
    let id = fmt(m, id)?;
    Ok(l::prefix_operator(
        sign_tk,
        id,
        l::PrefixOperatorFormat::WithoutSpacing,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.posConfigItem",
    decl = "Lean.Fmt.fmtPosConfigItem",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1582"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPosConfigItem", boxed)]
pub fn fmt_pos_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        signed_config_item(m, &stx, K_POS_CONFIG_ITEM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.negConfigItem",
    decl = "Lean.Fmt.fmtNegConfigItem",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1590"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNegConfigItem", boxed)]
pub fn fmt_neg_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        signed_config_item(m, &stx, K_NEG_CONFIG_ITEM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.valConfigItem",
    decl = "Lean.Fmt.fmtValConfigItem",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1598"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtValConfigItem", boxed)]
pub fn fmt_val_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VAL_CONFIG_ITEM.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        named_argument_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.withAnonymousAntiquot",
    decl = "Lean.Fmt.fmtWithAnonymousAntiquot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1604"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithAnonymousAntiquot", boxed)]
pub fn fmt_with_anonymous_antiquot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_ANONYMOUS_ANTIQUOT.get()))?;
        named_argument_like(m, &stx)
    })
}

/// `fmtSufficesDecl`: `suffices $[id :]? goal kw rhs`.
#[allow(clippy::too_many_arguments)]
pub fn fmt_suffices_decl(
    m: &mut FmtM<'_>,
    suffices_tk: Syntax,
    id_q: Option<Syntax>,
    colon_tk_q: Option<Syntax>,
    goal: Syntax,
    kw_tk: Syntax,
    rhs: Syntax,
) -> R<TaggedDoc> {
    let suffices_tk = fmt(m, suffices_tk)?;
    let id = fmt_opt(m, id_q)?;
    let colon_tk = fmt_opt(m, colon_tk_q)?;
    let goal = fmt(m, goal)?;
    let kw_tk = fmt(m, kw_tk)?;
    let rhs = fmt(m, rhs)?;
    let id_goal = l::type_ascription(id, colon_tk, goal, l::InfixOperatorFormat::dense());
    let lhs = pseudo_app(&[suffices_tk, id_goal]);
    Ok(l::keyword_separated(
        lhs,
        kw_tk,
        rhs,
        l::KeywordSeparatedFormat::default(),
    ))
}

/// `suffices $[id :]? goal kw rhs; body`, `kw rhs` being `from proof` or `by tac`.
#[allow(clippy::too_many_arguments)]
fn suffices_instruction(
    m: &mut FmtM<'_>,
    suffices_tk: Syntax,
    id_q: Option<Syntax>,
    colon_tk_q: Option<Syntax>,
    goal: Syntax,
    kw_tk: Syntax,
    rhs: Syntax,
    semicolon_tk: Syntax,
    body: Syntax,
) -> R<TaggedDoc> {
    let mut components = vec![suffices_tk.clone()];
    components.extend(id_q.clone());
    components.extend(colon_tk_q.clone());
    components.extend([goal.clone(), kw_tk.clone(), rhs.clone()]);
    let decl = fmt_suffices_decl(m, suffices_tk, id_q, colon_tk_q, goal, kw_tk, rhs)?;
    fmt_term_instruction(m, decl, &components, Some(semicolon_tk), body)
}

/// `fmtSufficesFrom`: `suffices $[id :]? goal from proof; body`.
#[allow(clippy::too_many_arguments)]
pub fn fmt_suffices_from(
    m: &mut FmtM<'_>,
    suffices_tk: Syntax,
    id_q: Option<Syntax>,
    colon_tk_q: Option<Syntax>,
    goal: Syntax,
    from_tk: Syntax,
    proof: Syntax,
    semicolon_tk: Syntax,
    body: Syntax,
) -> R<TaggedDoc> {
    suffices_instruction(
        m,
        suffices_tk,
        id_q,
        colon_tk_q,
        goal,
        from_tk,
        proof,
        semicolon_tk,
        body,
    )
}

/// `fmtSufficesBy`: `suffices $[id :]? goal by tac; body`.
#[allow(clippy::too_many_arguments)]
pub fn fmt_suffices_by(
    m: &mut FmtM<'_>,
    suffices_tk: Syntax,
    id_q: Option<Syntax>,
    colon_tk_q: Option<Syntax>,
    goal: Syntax,
    by_tk: Syntax,
    tac: Syntax,
    semicolon_tk: Syntax,
    body: Syntax,
) -> R<TaggedDoc> {
    suffices_instruction(
        m,
        suffices_tk,
        id_q,
        colon_tk_q,
        goal,
        by_tk,
        tac,
        semicolon_tk,
        body,
    )
}

/// The `sufficesDecl` starts with `x :` (`x` an identifier or `_`) or with hygiene info, and ends
/// with `from proof` or `by tac`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.suffices",
    decl = "Lean.Fmt.fmtSuffices",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1638"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSuffices", boxed)]
pub fn fmt_suffices(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SUFFICES.get()))?;
        let decl = arg_of(&stx, 1, K_SUFFICES_DECL.get())?;
        let head = arg(&decl, 0);
        let (x, colon_tk) = if is_of_kind(&head, K_GROUP.get()) {
            let id = arg(&head, 0);
            let x = if is_of_kind(&id, K_IDENT.get()) {
                id
            } else {
                check(is_of_kind(&id, K_HOLE.get()))?;
                arg(&id, 0)
            };
            (Some(x), Some(arg(&head, 1)))
        } else {
            check(is_of_kind(&head, K_HYGIENE_INFO.get()))?;
            (None, None)
        };
        let goal = arg(&decl, 1);
        let rhs = arg(&decl, 2);
        if is_of_kind(&rhs, K_FROM_TERM.get()) {
            return fmt_suffices_from(
                m,
                arg(&stx, 0),
                x,
                colon_tk,
                goal,
                arg(&rhs, 0),
                arg(&rhs, 1),
                arg(&stx, 2),
                arg(&stx, 3),
            );
        }
        check(is_of_kind(&rhs, K_BY_TACTIC_PRIME.get()))?;
        let tac = arg_of(&rhs, 1, K_TACTIC_SEQ.get())?;
        fmt_suffices_by(
            m,
            arg(&stx, 0),
            x,
            colon_tk,
            goal,
            arg(&rhs, 0),
            tac,
            arg(&stx, 2),
            arg(&stx, 3),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.haveI",
    decl = "Lean.Fmt.fmtHaveI",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1660"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHaveI", boxed)]
pub fn fmt_have_i(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HAVE_I.get()))?;
        let_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letI",
    decl = "Lean.Fmt.fmtLetI",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1666"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetI", boxed)]
pub fn fmt_let_i(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_I.get()))?;
        let_like(m, &stx)
    })
}

/// `kw $decl:letDecl ;%$semicolonTk $body:term`, without configuration.
fn let_without_config(m: &mut FmtM<'_>, stx: &Syntax, kind: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, kind))?;
    let decl = arg_of(stx, 1, K_LET_DECL.get())?;
    fmt_let_term(m, arg(stx, 0), None, decl, arg(stx, 2), arg(stx, 3))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.let_fun",
    decl = "Lean.Fmt.fmtLetFun",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1672"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetFun", boxed)]
pub fn fmt_let_fun(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| let_without_config(m, &stx, K_LET_FUN.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.let_delayed",
    decl = "Lean.Fmt.fmtLetDelayed",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1678"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetDelayed", boxed)]
pub fn fmt_let_delayed(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let_without_config(m, &stx, K_LET_DELAYED.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.let_tmp",
    decl = "Lean.Fmt.fmtLetTmp",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1684"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetTmp", boxed)]
pub fn fmt_let_tmp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| let_without_config(m, &stx, K_LET_TMP.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.matchExprPat",
    decl = "Lean.Fmt.fmtMatchExprPat",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1690"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMatchExprPat", boxed)]
pub fn fmt_match_expr_pat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MATCH_EXPR_PAT.get()))?;
        let (id, at_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => {
                check(is_of_kind(&arg(&g, 0), K_IDENT.get()))?;
                (Some(arg(&g, 0)), Some(arg(&g, 1)))
            }
            None => (None, None),
        };
        let f = arg_of(&stx, 1, K_IDENT.get())?;
        let f = fmt(m, f)?;
        let binder_idents = fmt_array(m, &args(&arg(&stx, 2)))?;
        let mut rhs = vec![f];
        rhs.extend(binder_idents);
        let rhs = pseudo_app(&rhs);
        let id = fmt_opt(m, id)?;
        let at_tk = fmt_opt(m, at_tk)?;
        Ok(l::atomic(&[id, at_tk, rhs]))
    })
}

/// `| lhs => rhs` with `lhs` at argument 1 of kind `lhs_kind`.
fn match_expr_alt_like(m: &mut FmtM<'_>, stx: &Syntax, lhs_kind: &Name) -> R<l::Alt> {
    check(is_of_kind(&arg(stx, 1), lhs_kind))?;
    let pipe_tk = fmt(m, arg(stx, 0))?;
    let pat = fmt(m, arg(stx, 1))?;
    let arrow_tk = fmt(m, arg(stx, 2))?;
    let rhs = fmt(m, arg(stx, 3))?;
    let lhs = p::nested(l::spaced_atomic(&[pipe_tk, pat]));
    Ok(l::alt(&[lhs], arrow_tk, rhs, false))
}

/// `fmtMatchExprAlt`: `| pat => rhs`.
pub fn fmt_match_expr_alt(m: &mut FmtM<'_>, stx: Syntax) -> R<l::Alt> {
    check(is_of_kind(&stx, K_MATCH_EXPR_ALT.get()))?;
    match_expr_alt_like(m, &stx, K_MATCH_EXPR_PAT.get())
}

/// `fmtMatchExprElseAlt`: `| _ => rhs`.
pub fn fmt_match_expr_else_alt(m: &mut FmtM<'_>, stx: Syntax) -> R<l::Alt> {
    check(is_of_kind(&stx, K_MATCH_EXPR_ELSE_ALT.get()))?;
    match_expr_alt_like(m, &stx, K_HOLE.get())
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.matchExprAlts",
    decl = "Lean.Fmt.fmtMatchExprAlts",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1723"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMatchExprAlts", boxed)]
pub fn fmt_match_expr_alts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MATCH_EXPR_ALTS.get()))?;
        let mut alts = Vec::new();
        for alt in args(&p::get_stx_arg_bang(&stx, 0)?) {
            alts.push(fmt_match_expr_alt(m, alt)?);
        }
        let else_alt = fmt_match_expr_else_alt(m, p::get_stx_arg_bang(&stx, 1)?)?;
        alts.push(else_alt);
        Ok(l::alts(&alts, true))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.matchExpr",
    decl = "Lean.Fmt.fmtMatchExpr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1732"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMatchExpr", boxed)]
pub fn fmt_match_expr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MATCH_EXPR.get()))?;
        let alts = arg_of(&stx, 3, K_MATCH_EXPR_ALTS.get())?;
        let match_expr_tk = fmt(m, arg(&stx, 0))?;
        let discr = fmt(m, arg(&stx, 1))?;
        let lhs = pseudo_app(&[match_expr_tk, discr]);
        let with_tk = fmt(m, arg(&stx, 2))?;
        let alts = fmt(m, alts)?;
        Ok(l::keyword_separated(
            lhs,
            with_tk,
            alts,
            l::KeywordSeparatedFormat {
                allow_flattening: false,
                nested_rhs: false,
            },
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.letExpr",
    decl = "Lean.Fmt.fmtLetExpr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term.lean:1745"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetExpr", boxed)]
pub fn fmt_let_expr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_EXPR.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_MATCH_EXPR_PAT.get()))?;
        let components: Vec<Syntax> = (0..6).map(|i| arg(&stx, i)).collect();
        let let_expr_tk = fmt(m, arg(&stx, 0))?;
        let pat = fmt(m, arg(&stx, 1))?;
        let colon_eq_tk = fmt(m, arg(&stx, 2))?;
        let value = fmt(m, arg(&stx, 3))?;
        let pipe_tk = fmt(m, arg(&stx, 4))?;
        let alt = fmt(m, arg(&stx, 5))?;
        let assignment = l::assignment_declaration(pat, colon_eq_tk, value, false);
        let pipe_alt = p::nested(l::soft_spaced_atomic(&[pipe_tk, alt]));
        let decl = l::match_declaration(assignment, pipe_alt);
        let full_decl = l::let_decl(let_expr_tk, p::empty(), decl, l::LetTermFormat::default());
        fmt_term_instruction(m, full_decl, &components, Some(arg(&stx, 6)), arg(&stx, 7))
    })
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_parser_term_letpatdecl(a0: u8) -> lean_obj::Obj = "l_Lean_Parser_Term_letPatDecl";
        fn f_l_lean_parser_term_matchalts(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_Term_matchAlts";
        fn f_l_lean_parser_term_matchexprelsealt(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_Term_matchExprElseAlt";
        fn f_l_lean_parser_termparser(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_termParser";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.letPatDeclF", module = "Lean.Fmt.Formatters.Lean.Parser.Term")] pub c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_letpatdeclf "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.letPatDeclF" = {
        let x_1 = c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_letpatdeclf_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_letpatdeclf_closed_0 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.letPatDeclF._closed_0" = {
        let x_1 = 0u8;
        let x_2 = f_l_lean_parser_term_letpatdecl(x_1);
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.matchAlts", module = "Lean.Fmt.Formatters.Lean.Parser.Term")] pub c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchalts "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.matchAlts" = {
        let x_1 = c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchalts_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchalts_closed_0 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.matchAlts._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = f_l_lean_parser_termparser(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchalts_closed_1 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.matchAlts._closed_1" = {
        let x_1 = c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchalts_closed_0();
        let x_2 = f_l_lean_parser_term_matchalts(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.matchExprElseAltF", module = "Lean.Fmt.Formatters.Lean.Parser.Term")] pub c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchexprelsealtf "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.matchExprElseAltF" = {
        let x_1 = c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchexprelsealtf_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchexprelsealtf_closed_0 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.0.Lean.Fmt.matchExprElseAltF._closed_0" = {
        let x_1 = c_l_private_lean_fmt_formatters_lean_parser_term_0_lean_fmt_matchalts_closed_0();
        let x_2 = f_l_lean_parser_term_matchexprelsealt(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.fmtStr.instInhabitedElement", module = "Lean.Fmt.Formatters.Lean.Parser.Term")] pub c_l_lean_fmt_fmtstr_instinhabitedelement "Lean.Fmt.fmtStr.instInhabitedElement" = {
        let x_1 = c_l_lean_fmt_fmtstr_instinhabitedelement_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.fmtStr.instInhabitedElement.default", module = "Lean.Fmt.Formatters.Lean.Parser.Term")] pub c_l_lean_fmt_fmtstr_instinhabitedelement_default "Lean.Fmt.fmtStr.instInhabitedElement.default" = {
        let x_1 = c_l_lean_fmt_fmtstr_instinhabitedelement_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_fmtstr_instinhabitedelement_default_closed_0 "Lean.Fmt.fmtStr.instInhabitedElement.default._closed_0" = {
        let x_1 = s("");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_fmtstr_instinhabitedelement_default_closed_1 "Lean.Fmt.fmtStr.instInhabitedElement.default._closed_1" = {
        let x_1 = c_l_lean_fmt_fmtstr_instinhabitedelement_default_closed_0();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
}
