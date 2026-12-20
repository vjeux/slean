//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Syntax.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::basic::fmt_raw;
use crate::fmt::common_formatters::{
    fmt_decl_with_modifiers, fmt_named_argument_term, fmt_named_argument_term_q,
};
use crate::fmt::formatters::prelude::*;
use crate::fmt::layouts::MetaApplicationTerm as Term;

crate::static_name! {
    K_PRECEDENCE = "Lean.Parser.precedence";
    K_PAREN = "Lean.Parser.Syntax.paren";
    K_CAT = "Lean.Parser.Syntax.cat";
    K_UNARY = "Lean.Parser.Syntax.unary";
    K_BINARY = "Lean.Parser.Syntax.binary";
    K_SEP_BY = "Lean.Parser.Syntax.sepBy";
    K_SEP_BY1 = "Lean.Parser.Syntax.sepBy1";
    K_ATOM = "Lean.Parser.Syntax.atom";
    K_NON_RESERVED = "Lean.Parser.Syntax.nonReserved";
    K_UNICODE_ATOM = "Lean.Parser.Syntax.unicodeAtom";
    K_NAMED_NAME = "Lean.Parser.Command.namedName";
    K_NAMED_PRIO = "Lean.Parser.Command.namedPrio";
    K_IDENT_PREC = "Lean.Parser.Command.identPrec";
    K_MIXFIX = "Lean.Parser.Command.mixfix";
    K_NOTATION = "Lean.Parser.Command.notation";
    K_MACRO_RULES = "Lean.Parser.Command.macro_rules";
    K_SYNTAX = "Lean.Parser.Command.syntax";
    K_SYNTAX_ABBREV = "Lean.Parser.Command.syntaxAbbrev";
    K_SYNTAX_CAT = "Lean.Parser.Command.syntaxCat";
    K_MACRO_ARG = "Lean.Parser.Command.macroArg";
    K_MACRO_RHS = "Lean.Parser.Command.macroRhs";
    K_MACRO = "Lean.Parser.Command.macro";
    K_MACRO_TAIL = "Lean.Parser.Command.macroTail";
    K_ELAB_RULES = "Lean.Parser.Command.elab_rules";
    K_ELAB = "Lean.Parser.Command.elab";
    K_ELAB_TAIL = "Lean.Parser.Command.elabTail";
    K_BINDER_PREDICATE = "Lean.Parser.Command.binderPredicate";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_ATTRIBUTES = "Lean.Parser.Term.attributes";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_MATCH_ALTS = "Lean.Parser.Term.matchAlts";
    K_IDENT = "ident";
    K_STR = "str";
}

/// `metaDeclarationSignature`: the keyword with its suffix and parameters, the meta signature, and
/// the optional `: <kind>`.
pub fn meta_declaration_signature(
    decl_tk: TaggedDoc,
    decl_suffix_q: TaggedDoc,
    decl_params: &[TaggedDoc],
    meta_signature_q: TaggedDoc,
    colon_tk_q: TaggedDoc,
    kind_q: TaggedDoc,
) -> TaggedDoc {
    let full_decl_tk = full_decl_tk(decl_tk, decl_suffix_q, decl_params);
    let lhs = l::horizontal_or_vertical(&[full_decl_tk, meta_signature_q], true);
    p::hard_nested(l::horizontal_or_vertical(
        &[
            lhs,
            l::prefix_operator(colon_tk_q, kind_q, l::PrefixOperatorFormat::WithSpacing),
        ],
        true,
    ))
}

/// The keyword, its suffix and its parameters: `pseudoApplication (#[prefixOperator declTk
/// declSuffix? .withoutSpacing] ++ declParams)`.
fn full_decl_tk(
    decl_tk: TaggedDoc,
    decl_suffix_q: TaggedDoc,
    decl_params: &[TaggedDoc],
) -> TaggedDoc {
    let mut terms = vec![l::prefix_operator(
        decl_tk,
        decl_suffix_q,
        l::PrefixOperatorFormat::WithoutSpacing,
    )];
    terms.extend_from_slice(decl_params);
    l::pseudo_application(&terms, l::PseudoApplicationFormat::default())
}

/// `fmtMetaDeclarationSignature`
pub fn fmt_meta_declaration_signature(
    m: &mut FmtM<'_>,
    decl_tk: Syntax,
    decl_suffix_q: Option<Syntax>,
    decl_params: &[TaggedDoc],
    meta_signature_q: TaggedDoc,
    colon_tk_q: Option<Syntax>,
    kind_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let decl_tk = fmt(m, decl_tk)?;
    let decl_suffix_q = fmt_opt(m, decl_suffix_q)?;
    let colon_tk_q = fmt_opt(m, colon_tk_q)?;
    let kind_q = fmt_opt(m, kind_q)?;
    Ok(meta_declaration_signature(
        decl_tk,
        decl_suffix_q,
        decl_params,
        meta_signature_q,
        colon_tk_q,
        kind_q,
    ))
}

/// `fmtElabDeclarationSignature`
#[allow(clippy::too_many_arguments)]
pub fn fmt_elab_declaration_signature(
    m: &mut FmtM<'_>,
    decl_tk: Syntax,
    decl_suffix_q: Option<Syntax>,
    decl_params: &[TaggedDoc],
    meta_signature: TaggedDoc,
    colon_tk_q: Option<Syntax>,
    kind_q: Option<Syntax>,
    le_tk_q: Option<Syntax>,
    expected_type_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let decl_tk = fmt(m, decl_tk)?;
    let decl_suffix_q = fmt_opt(m, decl_suffix_q)?;
    let colon_tk_q = fmt_opt(m, colon_tk_q)?;
    let kind_q = fmt_opt(m, kind_q)?;
    let le_tk_q = fmt_opt(m, le_tk_q)?;
    let expected_type_q = fmt_opt(m, expected_type_q)?;
    let full_decl_tk = full_decl_tk(decl_tk, decl_suffix_q, decl_params);
    let lhs = l::horizontal_or_vertical(&[full_decl_tk, meta_signature], true);
    Ok(l::infix_operator(
        &[lhs, colon_tk_q, kind_q, le_tk_q, expected_type_q],
        l::InfixOperatorFormat::sparse(),
    ))
}

/// `fmtMetaAssignmentDeclaration`
#[allow(clippy::too_many_arguments)]
pub fn fmt_meta_assignment_declaration(
    m: &mut FmtM<'_>,
    doc_comment_q: Option<Syntax>,
    attributes_q: Option<Syntax>,
    mods: &[Option<Syntax>],
    decl_tk: Syntax,
    decl_suffix_q: Option<Syntax>,
    decl_params: &[TaggedDoc],
    meta_signature: TaggedDoc,
    colon_tk_q: Option<Syntax>,
    kind_q: Option<Syntax>,
    sep_tk: Syntax,
    body: Syntax,
    raw_body: bool,
) -> R<TaggedDoc> {
    let signature = fmt_meta_declaration_signature(
        m,
        decl_tk,
        decl_suffix_q,
        decl_params,
        meta_signature,
        colon_tk_q,
        kind_q,
    )?;
    let sep_tk = fmt(m, sep_tk)?;
    let body = if raw_body {
        fmt_raw(m, false, body)?
    } else {
        fmt(m, body)?
    };
    let decl = l::assignment_declaration(signature, sep_tk, body, false);
    fmt_decl_with_modifiers(m, doc_comment_q, attributes_q, mods, decl)
}

/// `fmtMetaMatchDeclaration`
#[allow(clippy::too_many_arguments)]
pub fn fmt_meta_match_declaration(
    m: &mut FmtM<'_>,
    doc_comment_q: Option<Syntax>,
    attributes_q: Option<Syntax>,
    mods: &[Option<Syntax>],
    decl_tk: Syntax,
    decl_suffix_q: Option<Syntax>,
    decl_params: &[TaggedDoc],
    meta_signature: TaggedDoc,
    colon_tk_q: Option<Syntax>,
    kind_q: Option<Syntax>,
    match_alts: Syntax,
) -> R<TaggedDoc> {
    let signature = fmt_meta_declaration_signature(
        m,
        decl_tk,
        decl_suffix_q,
        decl_params,
        meta_signature,
        colon_tk_q,
        kind_q,
    )?;
    let match_alts = fmt(m, match_alts)?;
    let decl = l::match_declaration(signature, match_alts);
    fmt_decl_with_modifiers(m, doc_comment_q, attributes_q, mods, decl)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.precedence",
    decl = "Lean.Fmt.fmtPrecedence",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:88"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrecedence", boxed)]
pub fn fmt_precedence(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRECEDENCE.get()))?;
        let colon_tk = fmt(m, arg(&stx, 0))?;
        let prec = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            colon_tk,
            prec,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.paren",
    decl = "Lean.Fmt.fmtSyntaxParen",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:96"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxParen", boxed)]
pub fn fmt_syntax_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PAREN.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let mut args_ = fmt_array(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        if args_.len() > 1 {
            args_[0] = p::hard_nested(args_[0].clone());
        }
        let args_ = l::fill(&args_);
        Ok(l::parens(lb_tk, args_, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.cat",
    decl = "Lean.Fmt.fmtSyntaxCat",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:108"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxCat", boxed)]
pub fn fmt_syntax_cat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CAT.get()))?;
        let cat_id = arg_of(&stx, 0, K_IDENT.get())?;
        let prec = opt_of(&stx, 1, Some(K_PRECEDENCE.get()))?;
        let cat_id = fmt(m, cat_id)?;
        let prec = fmt_opt(m, prec)?;
        Ok(l::prefix_operator(
            cat_id,
            prec,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.unary",
    decl = "Lean.Fmt.fmtSyntaxUnary",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:116"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxUnary", boxed)]
pub fn fmt_syntax_unary(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNARY.get()))?;
        let parser_id = arg_of(&stx, 0, K_IDENT.get())?;
        let parser_id = fmt(m, parser_id)?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let args_ = fmt_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let lb = l::atomic(&[parser_id, lb_tk]);
        Ok(l::meta_application(lb, &[Term::Elems(args_)], rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.binary",
    decl = "Lean.Fmt.fmtSyntaxBinary",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:127"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxBinary", boxed)]
pub fn fmt_syntax_binary(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BINARY.get()))?;
        let parser_id = arg_of(&stx, 0, K_IDENT.get())?;
        let parser_id = fmt(m, parser_id)?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let args1 = fmt_array(m, &args(&arg(&stx, 2)))?;
        let comma_tk = fmt(m, arg(&stx, 3))?;
        let args2 = fmt_array(m, &args(&arg(&stx, 4)))?;
        let rb_tk = fmt(m, arg(&stx, 5))?;
        let lb = l::atomic(&[parser_id, lb_tk]);
        let terms = [Term::Elems(args1), Term::Sep(comma_tk), Term::Elems(args2)];
        Ok(l::meta_application(lb, &terms, rb_tk))
    })
}

/// The `sepBy(…)` and `sepBy1(…)` arguments: `sepBy(%$lbTk $[$args]* ,%$comma₁Tk $sepStr:str
/// $[,%$comma₂Tk? $[$sepParserArgs?]*]? $[,%$comma₃Tk? allowTrailingSep%$allowTrailingSepTk?]?
/// )%$rbTk`.
fn sep_by(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let sep_str = arg_of(stx, 3, K_STR.get())?;
    let (comma2_tk, sep_parser_args) = match opt_group(stx, 4, 2)? {
        Some(g) => (Some(arg(&g, 0)), args(&arg(&g, 1))),
        None => (None, Vec::new()),
    };
    let (comma3_tk, allow_trailing_sep_tk) = match opt_group(stx, 5, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    };
    let lb_tk = fmt(m, arg(stx, 0))?;
    let args_ = fmt_array(m, &args(&arg(stx, 1)))?;
    let comma1_tk = fmt(m, arg(stx, 2))?;
    let sep_str = fmt(m, sep_str)?;
    let comma2_tk = fmt_opt(m, comma2_tk)?;
    let sep_parser_args = fmt_array(m, &sep_parser_args)?;
    let comma3_tk = fmt_opt(m, comma3_tk)?;
    let allow_trailing_sep_tk = fmt_opt(m, allow_trailing_sep_tk)?;
    let rb_tk = fmt(m, arg(stx, 6))?;
    let terms = [
        Term::Elems(args_),
        Term::Sep(comma1_tk),
        Term::Elems(vec![sep_str]),
        Term::Sep(comma2_tk),
        Term::Elems(sep_parser_args),
        Term::Sep(comma3_tk),
        Term::Elems(vec![allow_trailing_sep_tk]),
    ];
    Ok(l::meta_application(lb_tk, &terms, rb_tk))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.sepBy",
    decl = "Lean.Fmt.fmtSyntaxSepBy",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:141"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxSepBy", boxed)]
pub fn fmt_syntax_sep_by(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SEP_BY.get()))?;
        sep_by(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.sepBy1",
    decl = "Lean.Fmt.fmtSyntaxSepBy1",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:168"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxSepBy1", boxed)]
pub fn fmt_syntax_sep_by1(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SEP_BY1.get()))?;
        sep_by(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.atom",
    decl = "Lean.Fmt.fmtSyntaxAtom",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:195"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxAtom", boxed)]
pub fn fmt_syntax_atom(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ATOM.get()))?;
        let atom_str = arg_of(&stx, 0, K_STR.get())?;
        fmt(m, atom_str)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.nonReserved",
    decl = "Lean.Fmt.fmtSyntaxNonReserved",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:200"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxNonReserved", boxed)]
pub fn fmt_syntax_non_reserved(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NON_RESERVED.get()))?;
        let atom_str = arg_of(&stx, 1, K_STR.get())?;
        let amp_tk = fmt(m, arg(&stx, 0))?;
        let atom_str = fmt(m, atom_str)?;
        Ok(l::atomic(&[amp_tk, atom_str]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Syntax.unicodeAtom",
    decl = "Lean.Fmt.fmtSyntaxUnicodeAtom",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:208"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxUnicodeAtom", boxed)]
pub fn fmt_syntax_unicode_atom(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNICODE_ATOM.get()))?;
        let unicode_str = arg_of(&stx, 1, K_STR.get())?;
        let ascii_str = arg_of(&stx, 3, K_STR.get())?;
        let (comma2_tk, preserve_for_pp_tk) = match opt_group(&stx, 4, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let unicode_str = fmt(m, unicode_str)?;
        let comma1_tk = fmt(m, arg(&stx, 2))?;
        let ascii_str = fmt(m, ascii_str)?;
        let comma2_tk = fmt_opt(m, comma2_tk)?;
        let preserve_for_pp_tk = fmt_opt(m, preserve_for_pp_tk)?;
        let terms = [
            Term::Elems(vec![unicode_str]),
            Term::Sep(comma1_tk),
            Term::Elems(vec![ascii_str]),
            Term::Sep(comma2_tk),
            Term::Elems(vec![preserve_for_pp_tk]),
        ];
        let rb_tk = fmt(m, arg(&stx, 5))?;
        Ok(l::meta_application(lb_tk, &terms, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.namedName",
    decl = "Lean.Fmt.fmtNamedName",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:227"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNamedName", boxed)]
pub fn fmt_named_name(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NAMED_NAME.get()))?;
        let name = arg_of(&stx, 3, K_IDENT.get())?;
        fmt_named_argument_term(
            m,
            arg(&stx, 0),
            arg(&stx, 1),
            arg(&stx, 2),
            name,
            arg(&stx, 4),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.identPrec",
    decl = "Lean.Fmt.fmtIdentPrec",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:233"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIdentPrec", boxed)]
pub fn fmt_ident_prec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IDENT_PREC.get()))?;
        let id = arg_of(&stx, 0, K_IDENT.get())?;
        let prec = opt_of(&stx, 1, Some(K_PRECEDENCE.get()))?;
        let id = fmt(m, id)?;
        let prec = fmt_opt(m, prec)?;
        Ok(l::prefix_operator(
            id,
            prec,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.prefix",
    decl = "Lean.Fmt.fmtPrefix",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:241"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrefix", boxed)]
pub fn fmt_prefix(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.infix",
    decl = "Lean.Fmt.fmtInfix",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:244"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInfix", boxed)]
pub fn fmt_infix(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.infixl",
    decl = "Lean.Fmt.fmtInfixl",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:247"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInfixl", boxed)]
pub fn fmt_infixl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.infixr",
    decl = "Lean.Fmt.fmtInfixr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:250"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInfixr", boxed)]
pub fn fmt_infixr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.postfix",
    decl = "Lean.Fmt.fmtPostfix",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:253"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPostfix", boxed)]
pub fn fmt_postfix(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

/// The optional `$[$docComment?:docComment]? $[$attributes?:attributes]?` prefix of the meta
/// commands, at arguments 0 and 1.
fn doc_comment_and_attributes(stx: &Syntax) -> R<(Option<Syntax>, Option<Syntax>)> {
    let doc_comment = opt_of(stx, 0, Some(K_DOC_COMMENT.get()))?;
    let attributes = opt_of(stx, 1, Some(K_ATTRIBUTES.get()))?;
    Ok((doc_comment, attributes))
}

/// The optional `$[$namedName?:namedName]? $[$namedPrio?:namedPrio]?` at arguments `i` and
/// `i + 1`.
fn named_name_and_prio(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    let named_name = opt_of(stx, i, Some(K_NAMED_NAME.get()))?;
    let named_prio = opt_of(stx, i + 1, Some(K_NAMED_PRIO.get()))?;
    Ok((named_name, named_prio))
}

/// `$[$args:macroArg]*` at argument `i`: each argument must be a `macroArg`.
fn macro_args(stx: &Syntax, i: usize) -> R<Vec<Syntax>> {
    let args_ = args(&arg(stx, i));
    for a in &args_ {
        check(is_of_kind(a, K_MACRO_ARG.get()))?;
    }
    Ok(args_)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.mixfix",
    decl = "Lean.Fmt.fmtMixfix",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:256"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMixfix", boxed)]
pub fn fmt_mixfix(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MIXFIX.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let prec = arg_of(&stx, 4, K_PRECEDENCE.get())?;
        let (named_name, named_prio) = named_name_and_prio(&stx, 5)?;
        let named_name = fmt_opt(m, named_name)?;
        let named_prio = fmt_opt(m, named_prio)?;
        let item = fmt(m, arg(&stx, 7))?;
        let meta_signature = l::fill(&[item]);
        // Mixfix bodies are elaborated as quotations, so we format them as such
        fmt_meta_assignment_declaration(
            m,
            doc_comment,
            attributes,
            &[Some(attr_kind)],
            arg(&stx, 3),
            Some(prec),
            &[named_name, named_prio],
            meta_signature,
            None,
            None,
            arg(&stx, 8),
            arg(&stx, 9),
            true,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.notation",
    decl = "Lean.Fmt.fmtNotation",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:274"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNotation", boxed)]
pub fn fmt_notation(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NOTATION.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let prec = opt_of(&stx, 4, Some(K_PRECEDENCE.get()))?;
        let (named_name, named_prio) = named_name_and_prio(&stx, 5)?;
        let named_name = fmt_opt(m, named_name)?;
        let named_prio = fmt_opt(m, named_prio)?;
        let items = fmt_array(m, &args(&arg(&stx, 7)))?;
        let meta_signature = l::fill(&items);
        // Notation bodies are elaborated as quotations, so we format them as such
        fmt_meta_assignment_declaration(
            m,
            doc_comment,
            attributes,
            &[Some(attr_kind)],
            arg(&stx, 3),
            prec,
            &[named_name, named_prio],
            meta_signature,
            None,
            None,
            arg(&stx, 8),
            arg(&stx, 9),
            true,
        )
    })
}

/// The optional `(%$lbTk? kind%$kindTk? :=%$colonEqTk? $kindId?:ident )%$rbTk?` at argument `i`:
/// its five components.
fn kind_param(stx: &Syntax, i: usize) -> R<Option<[Syntax; 5]>> {
    let Some(g) = opt_group(stx, i, 5)? else {
        return Ok(None);
    };
    let kind_id = arg_of(&g, 3, K_IDENT.get())?;
    Ok(Some([
        arg(&g, 0),
        arg(&g, 1),
        arg(&g, 2),
        kind_id,
        arg(&g, 4),
    ]))
}

/// `fmtNamedArgumentTerm?` over the optional components of a named parameter.
fn fmt_named_param(m: &mut FmtM<'_>, param: Option<[Syntax; 5]>) -> R<TaggedDoc> {
    match param {
        Some([lb_tk, name_tk, colon_eq_tk, value, rb_tk]) => fmt_named_argument_term_q(
            m,
            Some(lb_tk),
            Some(name_tk),
            Some(colon_eq_tk),
            Some(value),
            Some(rb_tk),
        ),
        None => fmt_named_argument_term_q(m, None, None, None, None, None),
    }
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.macro_rules",
    decl = "Lean.Fmt.fmtMacroRules",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:292"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMacroRules", boxed)]
pub fn fmt_macro_rules(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MACRO_RULES.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let kind_param = kind_param(&stx, 4)?;
        let alts = arg_of(&stx, 5, K_MATCH_ALTS.get())?;
        let kind_param = fmt_named_param(m, kind_param)?;
        fmt_meta_match_declaration(
            m,
            doc_comment,
            attributes,
            &[Some(attr_kind)],
            arg(&stx, 3),
            None,
            &[kind_param],
            p::empty(),
            None,
            None,
            alts,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.syntax",
    decl = "Lean.Fmt.fmtSyntaxCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:305"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxCmd", boxed)]
pub fn fmt_syntax_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYNTAX.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let prec = opt_of(&stx, 4, Some(K_PRECEDENCE.get()))?;
        let (named_name, named_prio) = named_name_and_prio(&stx, 5)?;
        let cat = arg_of(&stx, 9, K_IDENT.get())?;
        let named_name = fmt_opt(m, named_name)?;
        let named_prio = fmt_opt(m, named_prio)?;
        let args_ = fmt_array(m, &args(&arg(&stx, 7)))?;
        let meta_signature = l::fill(&args_);
        let signature = fmt_meta_declaration_signature(
            m,
            arg(&stx, 3),
            prec,
            &[named_name, named_prio],
            meta_signature,
            Some(arg(&stx, 8)),
            Some(cat),
        )?;
        fmt_decl_with_modifiers(m, doc_comment, attributes, &[Some(attr_kind)], signature)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.syntaxAbbrev",
    decl = "Lean.Fmt.fmtSyntaxAbbrev",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:323"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntaxAbbrev", boxed)]
pub fn fmt_syntax_abbrev(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYNTAX_ABBREV.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let visibility = opt_of(&stx, 1, None)?;
        let id = arg_of(&stx, 3, K_IDENT.get())?;
        let syntax_tk = fmt(m, arg(&stx, 2))?;
        let id = fmt(m, id)?;
        let signature =
            l::pseudo_application(&[syntax_tk, id], l::PseudoApplicationFormat::default());
        let colon_eq_tk = fmt(m, arg(&stx, 4))?;
        let args_ = fmt_array(m, &args(&arg(&stx, 5)))?;
        let body = p::with_position(l::fill(&args_));
        let decl = l::assignment_declaration(signature, colon_eq_tk, body, false);
        fmt_decl_with_modifiers(m, doc_comment, None, &[visibility], decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.catBehaviorBoth",
    decl = "Lean.Fmt.fmtCatBehaviorBoth",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:338"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCatBehaviorBoth", boxed)]
pub fn fmt_cat_behavior_both(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.catBehaviorSymbol",
    decl = "Lean.Fmt.fmtCatBehaviorSymbol",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:341"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCatBehaviorSymbol", boxed)]
pub fn fmt_cat_behavior_symbol(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.syntaxCat",
    decl = "Lean.Fmt.fmtDeclareSyntaxCat",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:344"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareSyntaxCat", boxed)]
pub fn fmt_declare_syntax_cat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYNTAX_CAT.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let cat_id = arg_of(&stx, 2, K_IDENT.get())?;
        let behavior_param = opt_group(&stx, 3, 5)?
            .map(|g| [arg(&g, 0), arg(&g, 1), arg(&g, 2), arg(&g, 3), arg(&g, 4)]);
        let doc_comment = fmt_opt(m, doc_comment)?;
        let declare_syntax_cat_tk = fmt(m, arg(&stx, 1))?;
        let cat_id = fmt(m, cat_id)?;
        let behavior_param = fmt_named_param(m, behavior_param)?;
        let decl = l::pseudo_application(
            &[declare_syntax_cat_tk, cat_id, behavior_param],
            l::PseudoApplicationFormat::default(),
        );
        Ok(l::lines(&[doc_comment, decl]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.macroArg",
    decl = "Lean.Fmt.fmtMacroArg",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:358"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMacroArg", boxed)]
pub fn fmt_macro_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MACRO_ARG.get()))?;
        let (id, colon_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => (Some(arg_of(&g, 0, K_IDENT.get())?), Some(arg(&g, 1))),
            None => (None, None),
        };
        let id = fmt_opt(m, id)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let a = fmt(m, arg(&stx, 1))?;
        Ok(l::atomic_infix_operator(&[id, colon_tk, a]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.macroRhs",
    decl = "Lean.Fmt.fmtMacroRhs",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:367"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMacroRhs", boxed)]
pub fn fmt_macro_rhs(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MACRO_RHS.get()))?;
        let rhs = fmt(m, arg(&stx, 0))?;
        Ok(p::with_position(rhs))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.macro",
    decl = "Lean.Fmt.fmtMacro",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:374"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMacro", boxed)]
pub fn fmt_macro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MACRO.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let prec = opt_of(&stx, 4, Some(K_PRECEDENCE.get()))?;
        let (named_name, named_prio) = named_name_and_prio(&stx, 5)?;
        let args_ = macro_args(&stx, 7)?;
        // `:%$colonTk $cat:ident =>%$darrowTk $rhs:macroRhs`
        let tail = arg_of(&stx, 8, K_MACRO_TAIL.get())?;
        let cat = arg_of(&tail, 1, K_IDENT.get())?;
        let rhs = arg_of(&tail, 3, K_MACRO_RHS.get())?;
        let named_name = fmt_opt(m, named_name)?;
        let named_prio = fmt_opt(m, named_prio)?;
        let args_ = fmt_array(m, &args_)?;
        let meta_signature = l::fill(&args_);
        fmt_meta_assignment_declaration(
            m,
            doc_comment,
            attributes,
            &[Some(attr_kind)],
            arg(&stx, 3),
            prec,
            &[named_name, named_prio],
            meta_signature,
            Some(arg(&tail, 0)),
            Some(cat),
            arg(&tail, 2),
            rhs,
            false,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.elab_rules",
    decl = "Lean.Fmt.fmtElabRules",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:392"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtElabRules", boxed)]
pub fn fmt_elab_rules(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ELAB_RULES.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let kind_param = kind_param(&stx, 4)?;
        let (cat_colon_tk, cat) = match opt_group(&stx, 5, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg_of(&g, 1, K_IDENT.get())?)),
            None => (None, None),
        };
        let (le_tk, expected_type) = match opt_group(&stx, 6, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg_of(&g, 1, K_IDENT.get())?)),
            None => (None, None),
        };
        let alts = arg_of(&stx, 7, K_MATCH_ALTS.get())?;
        let kind_param = fmt_named_param(m, kind_param)?;
        let signature = fmt_elab_declaration_signature(
            m,
            arg(&stx, 3),
            None,
            &[kind_param],
            p::empty(),
            cat_colon_tk,
            cat,
            le_tk,
            expected_type,
        )?;
        let alts = fmt(m, alts)?;
        let decl = l::match_declaration(signature, alts);
        fmt_decl_with_modifiers(m, doc_comment, attributes, &[Some(attr_kind)], decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.elab",
    decl = "Lean.Fmt.fmtElab",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:410"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtElab", boxed)]
pub fn fmt_elab(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ELAB.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let prec = opt_of(&stx, 4, Some(K_PRECEDENCE.get()))?;
        let (named_name, named_prio) = named_name_and_prio(&stx, 5)?;
        let args_ = macro_args(&stx, 7)?;
        // `:%$colonTk $cat:ident $[<=%$leTk? $expectedType?:ident]? =>%$darrowTk $rhs:term`
        let tail = arg_of(&stx, 8, K_ELAB_TAIL.get())?;
        let cat = arg_of(&tail, 1, K_IDENT.get())?;
        let (le_tk, expected_type) = match opt_group(&tail, 2, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg_of(&g, 1, K_IDENT.get())?)),
            None => (None, None),
        };
        let named_name = fmt_opt(m, named_name)?;
        let named_prio = fmt_opt(m, named_prio)?;
        let args_ = fmt_array(m, &args_)?;
        let darrow_tk = fmt(m, arg(&tail, 3))?;
        let rhs = fmt(m, arg(&tail, 4))?;
        let meta_signature = l::fill(&args_);
        let signature = fmt_elab_declaration_signature(
            m,
            arg(&stx, 3),
            prec,
            &[named_name, named_prio],
            meta_signature,
            Some(arg(&tail, 0)),
            Some(cat),
            le_tk,
            expected_type,
        )?;
        let decl = l::assignment_declaration(signature, darrow_tk, rhs, false);
        fmt_decl_with_modifiers(m, doc_comment, attributes, &[Some(attr_kind)], decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.binderPredicate",
    decl = "Lean.Fmt.fmtBinderPredicate",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Syntax.lean:433"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredicate", boxed)]
pub fn fmt_binder_predicate(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BINDER_PREDICATE.get()))?;
        let (doc_comment, attributes) = doc_comment_and_attributes(&stx)?;
        let attr_kind = opt_of(&stx, 2, Some(K_ATTR_KIND.get()))?;
        let (named_name, named_prio) = named_name_and_prio(&stx, 4)?;
        let binder_id = arg_of(&stx, 6, K_IDENT.get())?;
        let args_ = macro_args(&stx, 7)?;
        let named_name = fmt_opt(m, named_name)?;
        let named_prio = fmt_opt(m, named_prio)?;
        let binder_id = fmt(m, binder_id)?;
        let args_ = fmt_array(m, &args_)?;
        let mut items = vec![binder_id];
        items.extend(args_);
        let meta_signature = l::fill(&items);
        fmt_meta_assignment_declaration(
            m,
            doc_comment,
            attributes,
            &[attr_kind],
            arg(&stx, 3),
            None,
            &[named_name, named_prio],
            meta_signature,
            None,
            None,
            arg(&stx, 8),
            arg(&stx, 9),
            false,
        )
    })
}
