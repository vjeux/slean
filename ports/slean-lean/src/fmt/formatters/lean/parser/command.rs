//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Command.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::basic::{
    fmt_array_with_retained_intermediate_newlines_and_comments,
    fmt_trailing_with_retained_newlines_and_comments,
};
use crate::fmt::common_formatters::{
    fmt_assignment_declaration, fmt_binder, fmt_decl_with_decl_modifiers, fmt_decl_with_modifiers,
    fmt_declaration_signature, fmt_global_signature, fmt_inductive_like, fmt_match_declaration,
    fmt_named_argument_term, fmt_named_argument_term_q, fmt_structure_like, fmt_where_declaration,
};
use crate::fmt::formatters::lean::parser::term::{fmt_doc_comment_with, fmt_universe_annotation_q};
use crate::fmt::formatters::prelude::*;
use crate::fmt::primitives::{Component, Sep};

crate::static_name! {
    K_DECL_ID = "Lean.Parser.Command.declId";
    K_NAMED_PRIO = "Lean.Parser.Command.namedPrio";
    K_ABBREV = "Lean.Parser.Command.abbrev";
    K_DERIVING_CLASS = "Lean.Parser.Command.derivingClass";
    K_DEFINITION = "Lean.Parser.Command.definition";
    K_THEOREM = "Lean.Parser.Command.theorem";
    K_OPAQUE = "Lean.Parser.Command.opaque";
    K_INSTANCE = "Lean.Parser.Command.instance";
    K_AXIOM = "Lean.Parser.Command.axiom";
    K_EXAMPLE = "Lean.Parser.Command.example";
    K_RECALL_CMD = "Lean.Parser.Command.recallCmd";
    K_RECALL_QUESTION_CMD = "Lean.Parser.Command.recallQuestionCmd";
    K_CTOR = "Lean.Parser.Command.ctor";
    K_COMPUTED_FIELD = "Lean.Parser.Command.computedField";
    K_COMPUTED_FIELDS = "Lean.Parser.Command.computedFields";
    K_OPT_DERIVING = "Lean.Parser.Command.optDeriving";
    K_MONOTONICITY_BY = "Lean.Parser.Command.monotonicityBy";
    K_INDUCTIVE = "Lean.Parser.Command.inductive";
    K_COINDUCTIVE = "Lean.Parser.Command.coinductive";
    K_CLASS_INDUCTIVE = "Lean.Parser.Command.classInductive";
    K_STRUCT_PARENT = "Lean.Parser.Command.structParent";
    K_EXTENDS = "Lean.Parser.Command.extends";
    K_STRUCT_CTOR = "Lean.Parser.Command.structCtor";
    K_STRUCT_EXPLICIT_BINDER = "Lean.Parser.Command.structExplicitBinder";
    K_STRUCT_IMPLICIT_BINDER = "Lean.Parser.Command.structImplicitBinder";
    K_STRUCT_INST_BINDER = "Lean.Parser.Command.structInstBinder";
    K_STRUCT_SIMPLE_BINDER = "Lean.Parser.Command.structSimpleBinder";
    K_STRUCTURE = "Lean.Parser.Command.structure";
    K_STRUCT_FIELDS = "Lean.Parser.Command.structFields";
    K_DECLARATION = "Lean.Parser.Command.declaration";
    K_ERASE_ATTR = "Lean.Parser.Command.eraseAttr";
    K_ATTRIBUTE = "Lean.Parser.Command.attribute";
    K_SECTION = "Lean.Parser.Command.section";
    K_SECTION_HEADER = "Lean.Parser.Command.sectionHeader";
    K_NAMESPACE = "Lean.Parser.Command.namespace";
    K_END = "Lean.Parser.Command.end";
    K_VARIABLE = "Lean.Parser.Command.variable";
    K_SET_OPTION = "Lean.Parser.Command.set_option";
    K_IN = "Lean.Parser.Command.in";
    K_UNIVERSE = "Lean.Parser.Command.universe";
    K_EXPORT = "Lean.Parser.Command.export";
    K_ADD_DOC_STRING = "Lean.Parser.Command.addDocString";
    K_DERIVING = "Lean.Parser.Command.deriving";
    K_OPEN_RENAMING_ITEM = "Lean.Parser.Command.openRenamingItem";
    K_OPEN_HIDING = "Lean.Parser.Command.openHiding";
    K_OPEN_RENAMING = "Lean.Parser.Command.openRenaming";
    K_OPEN_ONLY = "Lean.Parser.Command.openOnly";
    K_OPEN_SIMPLE = "Lean.Parser.Command.openSimple";
    K_OPEN_SCOPED = "Lean.Parser.Command.openScoped";
    K_OPEN = "Lean.Parser.Command.open";
    K_TERM_OPEN = "Lean.Parser.Term.open";
    K_TACTIC_OPEN = "Lean.Parser.Tactic.open";
    K_TERM_SET_OPTION = "Lean.Parser.Term.set_option";
    K_TACTIC_SET_OPTION = "Lean.Parser.Tactic.set_option";
    K_CHECK_ASSERTIONS = "Lean.Parser.Command.checkAssertions";
    K_CHECK = "Lean.Parser.Command.check";
    K_CHECK_FAILURE = "Lean.Parser.Command.check_failure";
    K_IMPORT_PATH = "Lean.Parser.Command.importPath";
    K_ASSERT_NOT_EXISTS = "Lean.Parser.Command.assertNotExists";
    K_ASSERT_NOT_IMPORTED = "Lean.Parser.Command.assertNotImported";
    K_EVAL = "Lean.Parser.Command.eval";
    K_EVAL_BANG = "Lean.Parser.Command.evalBang";
    K_SYNTH = "Lean.Parser.Command.synth";
    K_PRINT = "Lean.Parser.Command.print";
    K_GEN_INJECTIVE_THEOREMS = "Lean.Parser.Command.genInjectiveTheorems";
    K_INCLUDE = "Lean.Parser.Command.include";
    K_OMIT = "Lean.Parser.Command.omit";
    K_PRINT_SIG = "Lean.Parser.Command.printSig";
    K_PRINT_AXIOMS = "Lean.Parser.Command.printAxioms";
    K_PRINT_EQNS = "Lean.Parser.Command.printEqns";
    K_PRINT_TAC_TAGS = "Lean.Parser.Command.printTacTags";
    K_WITH_EXPORTING = "Lean.Parser.Command.withExporting";
    K_WITH_WEAK_NAMESPACE = "Lean.Parser.Command.withWeakNamespace";
    K_DEPRECATED_SYNTAX = "Lean.Parser.Command.deprecatedSyntax";
    K_DEPRECATED_MODULE = "Lean.Parser.Command.deprecated_module";
    K_DOCS_TO_VERSO = "Lean.Parser.Command.docs_to_verso";
    K_REGISTER_TACTIC_TAG = "Lean.Parser.Command.register_tactic_tag";
    K_TACTIC_EXTENSION = "Lean.Parser.Command.tactic_extension";
    K_REGISTER_ERROR_EXPLANATION_STX = "Lean.Parser.Command.registerErrorExplanationStx";
    K_RECOMMENDED_SPELLING = "Lean.Parser.Command.recommended_spelling";
    K_INITIALIZE_KEYWORD = "Lean.Parser.Command.initializeKeyword";
    K_INITIALIZE = "Lean.Parser.Command.initialize";
    K_MUTUAL = "Lean.Parser.Command.mutual";
    K_DECL_MODIFIERS = "Lean.Parser.Command.declModifiers";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_OPT_DECL_SIG = "Lean.Parser.Command.optDeclSig";
    K_DECL_SIG = "Lean.Parser.Command.declSig";
    K_DECL_VAL_SIMPLE = "Lean.Parser.Command.declValSimple";
    K_DECL_VAL_EQNS = "Lean.Parser.Command.declValEqns";
    K_WHERE_STRUCT_INST = "Lean.Parser.Command.whereStructInst";
    K_STRUCT_INST_FIELDS = "Lean.Parser.Term.structInstFields";
    K_MATCH_ALTS_WHERE_DECLS = "Lean.Parser.Term.matchAltsWhereDecls";
    K_MATCH_ALTS = "Lean.Parser.Term.matchAlts";
    K_WHERE_DECLS = "Lean.Parser.Term.whereDecls";
    K_TYPE_SPEC = "Lean.Parser.Term.typeSpec";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_SUFFIX = "Lean.Parser.Termination.suffix";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_IDENT = "ident";
    K_STR = "str";
    K_GROUP = "group";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `{ allowFlattening := false, nestedRhs := nested_rhs }`
fn non_flattening(nested_rhs: bool) -> l::KeywordSeparatedFormat {
    l::KeywordSeparatedFormat {
        allow_flattening: false,
        nested_rhs,
    }
}

/// `tk e`: the keyword at argument 0 applied to the syntax at argument 1.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let e = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, e]))
}

/// `tk $ids*`: the keyword at argument 0 applied to the syntax array at argument 1.
fn keyword_applied_to_all(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let ids = fmt_array(m, &args(&arg(stx, 1)))?;
    let mut terms = vec![tk];
    terms.extend(ids);
    Ok(pseudo_app(&terms))
}

/// A declaration's signature `$binders* $[:%$typeAscriptionTk? $type?:term]?`.
struct DeclSig {
    binders: Vec<Syntax>,
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
}

/// The `optDeclSig` node at argument `i` of `stx`.
fn opt_decl_sig(stx: &Syntax, i: usize) -> R<DeclSig> {
    let sig = arg_of(stx, i, K_OPT_DECL_SIG.get())?;
    let (type_ascription_tk_q, type_q) = match opt_of(&sig, 1, Some(K_TYPE_SPEC.get()))? {
        Some(spec) => (Some(arg(&spec, 0)), Some(arg(&spec, 1))),
        None => (None, None),
    };
    Ok(DeclSig {
        binders: args(&arg(&sig, 0)),
        type_ascription_tk_q,
        type_q,
    })
}

/// The `declSig` node `$binders* :%$typeAscriptionTk $type:term` at argument `i` of `stx`.
fn decl_sig(stx: &Syntax, i: usize) -> R<DeclSig> {
    let sig = arg_of(stx, i, K_DECL_SIG.get())?;
    let spec = arg_of(&sig, 1, K_TYPE_SPEC.get())?;
    Ok(DeclSig {
        binders: args(&arg(&sig, 0)),
        type_ascription_tk_q: Some(arg(&spec, 0)),
        type_q: Some(arg(&spec, 1)),
    })
}

/// A declaration's value.
enum DeclVal {
    /// `declValSimple`: `:=%$colonEqTk $declBody:term $terminationSuffix:suffix
    /// $[$whereDecls?:whereDecls]?`
    Simple {
        colon_eq_tk: Syntax,
        decl_body: Syntax,
        termination_suffix_q: Option<Syntax>,
        where_decls_q: Option<Syntax>,
    },
    /// `declValEqns`, a `matchAltsWhereDecls` node: `$matchAlts:matchAlts
    /// $terminationSuffix:suffix $[$whereDecls?:whereDecls]?`
    Eqns {
        match_alts: Syntax,
        termination_suffix_q: Option<Syntax>,
        where_decls_q: Option<Syntax>,
    },
    /// `whereStructInst`: `where%$whereTk $fields:structInstField;* $[$whereDecls?:whereDecls]?`
    Where {
        where_tk: Syntax,
        fields: Vec<Syntax>,
        where_decls_q: Option<Syntax>,
    },
}

/// The `declVal` node `val` of a declaration.
fn decl_val(val: &Syntax) -> R<DeclVal> {
    if is_of_kind(val, K_DECL_VAL_SIMPLE.get()) {
        let termination_suffix = arg_of(val, 2, K_SUFFIX.get())?;
        let where_decls_q = opt_of(val, 3, Some(K_WHERE_DECLS.get()))?;
        return Ok(DeclVal::Simple {
            colon_eq_tk: arg(val, 0),
            decl_body: arg(val, 1),
            termination_suffix_q: Some(termination_suffix),
            where_decls_q,
        });
    }
    if is_of_kind(val, K_DECL_VAL_EQNS.get()) {
        let alts = arg_of(val, 0, K_MATCH_ALTS_WHERE_DECLS.get())?;
        let match_alts = arg_of(&alts, 0, K_MATCH_ALTS.get())?;
        let termination_suffix = arg_of(&alts, 1, K_SUFFIX.get())?;
        let where_decls_q = opt_of(&alts, 2, Some(K_WHERE_DECLS.get()))?;
        return Ok(DeclVal::Eqns {
            match_alts,
            termination_suffix_q: Some(termination_suffix),
            where_decls_q,
        });
    }
    check(is_of_kind(val, K_WHERE_STRUCT_INST.get()))?;
    let fields = arg_of(val, 1, K_STRUCT_INST_FIELDS.get())?;
    let where_decls_q = opt_of(val, 2, Some(K_WHERE_DECLS.get()))?;
    Ok(DeclVal::Where {
        where_tk: arg(val, 0),
        fields: args(&arg(&fields, 0)),
        where_decls_q,
    })
}

/// The `declVal` node `val` of a `recall`, whose quotation has no termination suffix and no
/// `where` declarations: its `suffix` node and `where` declarations are empty null nodes.
fn recall_decl_val(val: &Syntax) -> R<DeclVal> {
    let check_no_suffix = |suffix: &Syntax| -> R<()> {
        check(is_of_kind(suffix, K_SUFFIX.get()))?;
        check(matches_null(&arg(suffix, 0), 0))?;
        check(matches_null(&arg(suffix, 1), 0))
    };
    if is_of_kind(val, K_DECL_VAL_SIMPLE.get()) {
        check_no_suffix(&arg(val, 2))?;
        check(matches_null(&arg(val, 3), 0))?;
        return Ok(DeclVal::Simple {
            colon_eq_tk: arg(val, 0),
            decl_body: arg(val, 1),
            termination_suffix_q: None,
            where_decls_q: None,
        });
    }
    if is_of_kind(val, K_DECL_VAL_EQNS.get()) {
        let alts = arg_of(val, 0, K_MATCH_ALTS_WHERE_DECLS.get())?;
        let match_alts = arg_of(&alts, 0, K_MATCH_ALTS.get())?;
        check_no_suffix(&arg(&alts, 1))?;
        check(matches_null(&arg(&alts, 2), 0))?;
        return Ok(DeclVal::Eqns {
            match_alts,
            termination_suffix_q: None,
            where_decls_q: None,
        });
    }
    check(is_of_kind(val, K_WHERE_STRUCT_INST.get()))?;
    let fields = arg_of(val, 1, K_STRUCT_INST_FIELDS.get())?;
    check(matches_null(&arg(val, 2), 0))?;
    Ok(DeclVal::Where {
        where_tk: arg(val, 0),
        fields: args(&arg(&fields, 0)),
        where_decls_q: None,
    })
}

/// Formats the declaration `<declTk> <namedPrio?> <declId?> <sig> <val>` with the
/// common formatter of its kind of value.
fn fmt_decl_val(
    m: &mut FmtM<'_>,
    decl_tk: Syntax,
    named_prio_q: Option<Syntax>,
    decl_id_q: Option<Syntax>,
    sig: DeclSig,
    val: DeclVal,
) -> R<TaggedDoc> {
    let DeclSig {
        binders,
        type_ascription_tk_q,
        type_q,
    } = sig;
    match val {
        DeclVal::Simple {
            colon_eq_tk,
            decl_body,
            termination_suffix_q,
            where_decls_q,
        } => fmt_assignment_declaration(
            m,
            decl_tk,
            named_prio_q,
            decl_id_q,
            &binders,
            type_ascription_tk_q,
            type_q,
            Some(colon_eq_tk),
            decl_body,
            termination_suffix_q,
            where_decls_q,
        ),
        DeclVal::Eqns {
            match_alts,
            termination_suffix_q,
            where_decls_q,
        } => fmt_match_declaration(
            m,
            decl_tk,
            named_prio_q,
            decl_id_q,
            &binders,
            type_ascription_tk_q,
            type_q,
            match_alts,
            termination_suffix_q,
            where_decls_q,
        ),
        DeclVal::Where {
            where_tk,
            fields,
            where_decls_q,
        } => fmt_where_declaration(
            m,
            decl_tk,
            named_prio_q,
            decl_id_q,
            &binders,
            type_ascription_tk_q,
            type_q,
            where_tk,
            &fields,
            where_decls_q,
        ),
    }
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.eoi",
    decl = "Lean.Fmt.fmtEoi",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEoi", boxed, red_arg(x2))]
pub fn fmt_eoi(_stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |_| Ok(p::empty()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.quot",
    decl = "Lean.Fmt.fmtTermQuot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:22"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermQuot", boxed)]
pub fn fmt_term_quot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.moduleDoc",
    decl = "Lean.Fmt.fmtModuleDoc",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:25"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtModuleDoc", boxed)]
pub fn fmt_module_doc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        fmt_doc_comment_with(m, false, "/-!", "-/", stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.private",
    decl = "Lean.Fmt.fmtPrivate",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrivate", boxed)]
pub fn fmt_private(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.public",
    decl = "Lean.Fmt.fmtPublic",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:31"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPublic", boxed)]
pub fn fmt_public(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.protected",
    decl = "Lean.Fmt.fmtProtected",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtProtected", boxed)]
pub fn fmt_protected(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.meta",
    decl = "Lean.Fmt.fmtMeta",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:37"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMeta", boxed)]
pub fn fmt_meta(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.noncomputable",
    decl = "Lean.Fmt.fmtNoncomputable",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:40"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNoncomputable", boxed)]
pub fn fmt_noncomputable(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.unsafe",
    decl = "Lean.Fmt.fmtUnsafe",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnsafe", boxed)]
pub fn fmt_unsafe(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.partial",
    decl = "Lean.Fmt.fmtPartial",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:46"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPartial", boxed)]
pub fn fmt_partial(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.nonrec",
    decl = "Lean.Fmt.fmtNonrec",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:49"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNonrec", boxed)]
pub fn fmt_nonrec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.declId",
    decl = "Lean.Fmt.fmtDeclId",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:52"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclId", boxed)]
pub fn fmt_decl_id(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECL_ID.get()))?;
        let decl_id = arg_of(&stx, 0, K_IDENT.get())?;
        let (lb_tk, universe_ids, rb_tk) = match opt_group(&stx, 1, 3)? {
            Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
            None => (None, None, None),
        };
        let decl_id = fmt(m, decl_id)?;
        let universe_annotation = fmt_universe_annotation_q(m, lb_tk, universe_ids, rb_tk)?;
        Ok(l::atomic(&[decl_id, universe_annotation]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.namedPrio",
    decl = "Lean.Fmt.fmtNamedPrio",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:63"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNamedPrio", boxed)]
pub fn fmt_named_prio(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NAMED_PRIO.get()))?;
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
    "Lean.Parser.Command.abbrev",
    decl = "Lean.Fmt.fmtAbbrev",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:69"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAbbrev", boxed)]
pub fn fmt_abbrev(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ABBREV.get()))?;
        let decl_id = arg_of(&stx, 1, K_DECL_ID.get())?;
        let sig = opt_decl_sig(&stx, 2)?;
        let val = decl_val(&arg(&stx, 3))?;
        fmt_decl_val(m, arg(&stx, 0), None, Some(decl_id), sig, val)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.derivingClass",
    decl = "Lean.Fmt.fmtDerivingClass",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:93"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDerivingClass", boxed)]
pub fn fmt_deriving_class(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DERIVING_CLASS.get()))?;
        let (lb_tk, expose_tk, rb_tk) = match opt_group(&stx, 0, 3)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1)), Some(arg(&g, 2))),
            None => (None, None, None),
        };
        let lb_tk = fmt_opt(m, lb_tk)?;
        let expose_tk = fmt_opt(m, expose_tk)?;
        let rb_tk = fmt_opt(m, rb_tk)?;
        let class_term = fmt(m, arg(&stx, 1))?;
        let expose_attribute = l::bracketed(lb_tk, expose_tk, rb_tk, l::BracketFormat::dense());
        Ok(l::horizontal_or_vertical(
            &[expose_attribute, class_term],
            true,
        ))
    })
}

/// `fmtDerivingSuffix`: formats `deriving <classes>`.
pub fn fmt_deriving_suffix(
    m: &mut FmtM<'_>,
    deriving_tk_q: Option<Syntax>,
    classes_q: Option<Vec<Syntax>>,
) -> R<TaggedDoc> {
    let deriving_tk_q = fmt_opt(m, deriving_tk_q)?;
    let classes = classes_q.unwrap_or_default();
    let classes = fmt_tsep_array(m, &classes)?;
    Ok(l::keyword_prefixed_sep_fill(
        deriving_tk_q,
        ",",
        classes,
        l::KeywordPrefixedSepFillFormat::NonSticky,
    ))
}

/// The optional `deriving%$derivingTk? $classes?:derivingClass,*` at argument `i` of `stx`.
fn deriving_clause(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Vec<Syntax>>)> {
    Ok(match opt_group(stx, i, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1)))),
        None => (None, None),
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.definition",
    decl = "Lean.Fmt.fmtDefinition",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:113"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDefinition", boxed)]
pub fn fmt_definition(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEFINITION.get()))?;
        let decl_id = arg_of(&stx, 1, K_DECL_ID.get())?;
        let sig = opt_decl_sig(&stx, 2)?;
        let val = decl_val(&arg(&stx, 3))?;
        let (deriving_tk, classes) = deriving_clause(&stx, 4)?;
        let decl = fmt_decl_val(m, arg(&stx, 0), None, Some(decl_id), sig, val)?;
        let deriving = fmt_deriving_suffix(m, deriving_tk, classes)?;
        Ok(l::lines(&[decl, deriving]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.theorem",
    decl = "Lean.Fmt.fmtTheorem",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:149"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTheorem", boxed)]
pub fn fmt_theorem(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_THEOREM.get()))?;
        let decl_id = arg_of(&stx, 1, K_DECL_ID.get())?;
        let sig = decl_sig(&stx, 2)?;
        let val = decl_val(&arg(&stx, 3))?;
        fmt_decl_val(m, arg(&stx, 0), None, Some(decl_id), sig, val)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.opaque",
    decl = "Lean.Fmt.fmtOpaque",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:173"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOpaque", boxed)]
pub fn fmt_opaque(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OPAQUE.get()))?;
        let decl_id = arg_of(&stx, 1, K_DECL_ID.get())?;
        let sig = decl_sig(&stx, 2)?;
        let val = arg(&stx, 3);
        let opaque_tk = arg(&stx, 0);
        if matches_null(&val, 1) {
            let val = arg_of(&val, 0, K_DECL_VAL_SIMPLE.get())?;
            let termination_suffix = arg_of(&val, 2, K_SUFFIX.get())?;
            let where_decls_q = opt_of(&val, 3, Some(K_WHERE_DECLS.get()))?;
            let val = DeclVal::Simple {
                colon_eq_tk: arg(&val, 0),
                decl_body: arg(&val, 1),
                termination_suffix_q: Some(termination_suffix),
                where_decls_q,
            };
            return fmt_decl_val(m, opaque_tk, None, Some(decl_id), sig, val);
        }
        check(matches_null(&val, 0))?;
        fmt_declaration_signature(
            m,
            &[opaque_tk],
            None,
            Some(decl_id),
            &sig.binders,
            sig.type_ascription_tk_q,
            sig.type_q,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.instance",
    decl = "Lean.Fmt.fmtInstance",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:187"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInstance", boxed)]
pub fn fmt_instance(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INSTANCE.get()))?;
        let attr_kind = arg_of(&stx, 0, K_ATTR_KIND.get())?;
        let named_prio = opt_of(&stx, 2, Some(K_NAMED_PRIO.get()))?;
        let decl_id = opt_of(&stx, 3, Some(K_DECL_ID.get()))?;
        let sig = decl_sig(&stx, 4)?;
        let val = decl_val(&arg(&stx, 5))?;
        let attr_kind = fmt(m, attr_kind)?;
        let decl = fmt_decl_val(m, arg(&stx, 1), named_prio, decl_id, sig, val)?;
        Ok(l::spaced_atomic(&[attr_kind, decl]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.axiom",
    decl = "Lean.Fmt.fmtAxiom",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:220"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAxiom", boxed)]
pub fn fmt_axiom(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_AXIOM.get()))?;
        let decl_id = arg_of(&stx, 1, K_DECL_ID.get())?;
        let sig = decl_sig(&stx, 2)?;
        fmt_declaration_signature(
            m,
            &[arg(&stx, 0)],
            None,
            Some(decl_id),
            &sig.binders,
            sig.type_ascription_tk_q,
            sig.type_q,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.example",
    decl = "Lean.Fmt.fmtExample",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:227"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExample", boxed)]
pub fn fmt_example(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXAMPLE.get()))?;
        let sig = opt_decl_sig(&stx, 1)?;
        let val = decl_val(&arg(&stx, 2))?;
        fmt_decl_val(m, arg(&stx, 0), None, None, sig, val)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.recallCmd",
    decl = "Lean.Fmt.fmtRecallCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:251"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRecallCmd", boxed)]
pub fn fmt_recall_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RECALL_CMD.get()))?;
        // `$[$docComment?:docComment]?` is checked but not formatted.
        opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let id = arg_of(&stx, 2, K_IDENT.get())?;
        let sig = opt_decl_sig(&stx, 3)?;
        let val = arg(&stx, 4);
        check(matches_null(&val, 1))?;
        let val = recall_decl_val(&arg(&val, 0))?;
        fmt_decl_val(m, arg(&stx, 1), None, Some(id), sig, val)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.recallQuestionCmd",
    decl = "Lean.Fmt.fmtRecallQuestionCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:271"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRecallQuestionCmd", boxed)]
pub fn fmt_recall_question_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RECALL_QUESTION_CMD.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.ctor",
    decl = "Lean.Fmt.fmtCtor",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:279"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCtor", boxed)]
pub fn fmt_ctor(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CTOR.get()))?;
        let outer_doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let decl_modifiers = arg_of(&stx, 2, K_DECL_MODIFIERS.get())?;
        let id = arg_of(&stx, 3, K_IDENT.get())?;
        let sig = opt_decl_sig(&stx, 4)?;
        let outer_doc_comment = fmt_opt(m, outer_doc_comment)?;
        let alt_tk = fmt(m, arg(&stx, 1))?;
        let signature =
            fmt_global_signature(m, id, &sig.binders, sig.type_ascription_tk_q, sig.type_q)?;
        let decl = fmt_decl_with_decl_modifiers(m, decl_modifiers, signature)?;
        let ctor_decl = p::nested(l::spaced_atomic(&[alt_tk, decl]));
        Ok(l::lines(&[outer_doc_comment, ctor_decl]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.computedField",
    decl = "Lean.Fmt.fmtComputedField",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:293"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtComputedField", boxed)]
pub fn fmt_computed_field(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_COMPUTED_FIELD.get()))?;
        let decl_modifiers = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let match_alts = arg_of(&stx, 4, K_MATCH_ALTS.get())?;
        let signature = fmt_global_signature(m, id, &[], Some(arg(&stx, 2)), Some(arg(&stx, 3)))?;
        let match_alts = fmt(m, match_alts)?;
        let decl = l::match_declaration(signature, match_alts);
        fmt_decl_with_decl_modifiers(m, decl_modifiers, decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.computedFields",
    decl = "Lean.Fmt.fmtComputedFields",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:304"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtComputedFields", boxed)]
pub fn fmt_computed_fields(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_COMPUTED_FIELDS.get()))?;
        let with_tk = arg(&stx, 0);
        let with_tk_doc = fmt(m, with_tk.clone())?;
        let with_tk_trailing_doc =
            fmt_trailing_with_retained_newlines_and_comments(m, &with_tk, true)?;
        let fields_doc =
            fmt_array_with_retained_intermediate_newlines_and_comments(m, &args(&arg(&stx, 1)))?;
        Ok(p::nested(l::retained_whitespace(&[
            with_tk_doc,
            with_tk_trailing_doc,
            fields_doc,
        ])))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.optDeriving",
    decl = "Lean.Fmt.fmtOptDeriving",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:313"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOptDeriving", boxed)]
pub fn fmt_opt_deriving(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OPT_DERIVING.get()))?;
        let (deriving_tk, classes) = deriving_clause(&stx, 0)?;
        fmt_deriving_suffix(m, deriving_tk, classes)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.monotonicityBy",
    decl = "Lean.Fmt.fmtMonotonicityBy",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:320"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMonotonicityBy", boxed)]
pub fn fmt_monotonicity_by(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MONOTONICITY_BY.get()))?;
        let seq = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        let monotonicity_by_tk = fmt(m, arg(&stx, 0))?;
        let seq = fmt(m, seq)?;
        Ok(l::keyword_prefixed_seq(
            monotonicity_by_tk,
            seq,
            l::KeywordPrefixedSeqFormat::NonSticky,
        ))
    })
}

/// The optional separator token at argument 3 of an `inductive`-like command: `:=` or `where`.
fn inductive_sep_tk(stx: &Syntax) -> R<Option<Syntax>> {
    let sep = arg(stx, 3);
    if matches_null(&sep, 0) {
        return Ok(None);
    }
    check(matches_null(&sep, 1))?;
    Ok(Some(arg(&sep, 0)))
}

/// `inductive%$tk $declId:declId $sig:optDeclSig $[:=%$sepTk]? $ctors* $[$computedFields?]?
/// $optDeriving:optDeriving $[$monotonicityBy?]?`
fn inductive_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let decl_id = arg_of(stx, 1, K_DECL_ID.get())?;
    let sig = opt_decl_sig(stx, 2)?;
    let sep_tk = inductive_sep_tk(stx)?;
    let computed_fields = opt_of(stx, 5, Some(K_COMPUTED_FIELDS.get()))?;
    let opt_deriving = arg_of(stx, 6, K_OPT_DERIVING.get())?;
    let monotonicity_by = opt_of(stx, 7, Some(K_MONOTONICITY_BY.get()))?;
    fmt_inductive_like(
        m,
        &[arg(stx, 0)],
        decl_id,
        &sig.binders,
        sig.type_ascription_tk_q,
        sig.type_q,
        sep_tk,
        &args(&arg(stx, 4)),
        computed_fields,
        opt_deriving,
        monotonicity_by,
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.inductive",
    decl = "Lean.Fmt.fmtInductive",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:328"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInductive", boxed)]
pub fn fmt_inductive(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INDUCTIVE.get()))?;
        inductive_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.coinductive",
    decl = "Lean.Fmt.fmtCoinductive",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:350"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCoinductive", boxed)]
pub fn fmt_coinductive(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_COINDUCTIVE.get()))?;
        inductive_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.classInductive",
    decl = "Lean.Fmt.fmtClassInductive",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:372"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClassInductive", boxed)]
pub fn fmt_class_inductive(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLASS_INDUCTIVE.get()))?;
        // `class inductive` is a `group` node.
        let tks = arg_of(&stx, 0, K_GROUP.get())?;
        let decl_id = arg_of(&stx, 1, K_DECL_ID.get())?;
        let sig = opt_decl_sig(&stx, 2)?;
        let sep_tk = inductive_sep_tk(&stx)?;
        let opt_deriving = arg_of(&stx, 5, K_OPT_DERIVING.get())?;
        fmt_inductive_like(
            m,
            &[arg(&tks, 0), arg(&tks, 1)],
            decl_id,
            &sig.binders,
            sig.type_ascription_tk_q,
            sig.type_q,
            sep_tk,
            &args(&arg(&stx, 4)),
            None,
            opt_deriving,
            None,
        )
    })
}
#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structureTk",
    decl = "Lean.Fmt.fmtStructureTk",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:390"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructureTk", boxed)]
pub fn fmt_structure_tk(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.classTk",
    decl = "Lean.Fmt.fmtClassTk",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:393"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClassTk", boxed)]
pub fn fmt_class_tk(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structParent",
    decl = "Lean.Fmt.fmtStructParent",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:396"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructParent", boxed)]
pub fn fmt_struct_parent(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_PARENT.get()))?;
        let (to_parent_id, type_ascription_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => (Some(arg_of(&g, 0, K_IDENT.get())?), Some(arg(&g, 1))),
            None => (None, None),
        };
        let to_parent_id = fmt_opt(m, to_parent_id)?;
        let type_ascription_tk = fmt_opt(m, type_ascription_tk)?;
        let type_ = fmt(m, arg(&stx, 1))?;
        Ok(l::global_signature(
            &[to_parent_id],
            &[],
            type_ascription_tk,
            type_,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.extends",
    decl = "Lean.Fmt.fmtExtends",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:405"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExtends", boxed)]
pub fn fmt_extends(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXTENDS.get()))?;
        // The legacy `Term.optType` after the parents is not formatted.
        check(matches_null(&arg(&stx, 2), 0))?;
        let extends_tk = fmt(m, arg(&stx, 0))?;
        let struct_parents = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        Ok(l::keyword_prefixed_sep_fill(
            extends_tk,
            ",",
            struct_parents,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structCtor",
    decl = "Lean.Fmt.fmtStructCtor",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:417"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructCtor", boxed)]
pub fn fmt_struct_ctor(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_CTOR.get()))?;
        let decl_modifiers = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let ctor_id = arg_of(&stx, 1, K_IDENT.get())?;
        let signature = fmt_global_signature(m, ctor_id, &args(&arg(&stx, 2)), None, None)?;
        let ctor_tk = fmt(m, arg(&stx, 3))?;
        let decl = l::postfix_operator(
            p::hard_nested(signature),
            ctor_tk,
            l::PostfixOperatorFormat::WithSpacing,
        );
        fmt_decl_with_decl_modifiers(m, decl_modifiers, decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structExplicitBinder",
    decl = "Lean.Fmt.fmtStructExplicitBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:427"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructExplicitBinder", boxed)]
pub fn fmt_struct_explicit_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_EXPLICIT_BINDER.get()))?;
        let decl_modifiers = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let sig = opt_decl_sig(&stx, 3)?;
        let tactic_or_default = opt_of(&stx, 4, None)?;
        let binder = fmt_binder(
            m,
            &[arg(&stx, 1)],
            &args(&arg(&stx, 2)),
            &sig.binders,
            sig.type_ascription_tk_q,
            sig.type_q,
            tactic_or_default,
            &[arg(&stx, 5)],
            l::SignatureKind::Global,
        )?;
        fmt_decl_with_decl_modifiers(m, decl_modifiers, binder)
    })
}

/// `$declModifiers:declModifiers <lb> $ids:ident* $signature:declSig <rb>`
fn struct_bracketed_binder(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let decl_modifiers = arg_of(stx, 0, K_DECL_MODIFIERS.get())?;
    let sig = decl_sig(stx, 3)?;
    let binder = fmt_binder(
        m,
        &[arg(stx, 1)],
        &args(&arg(stx, 2)),
        &sig.binders,
        sig.type_ascription_tk_q,
        sig.type_q,
        None,
        &[arg(stx, 4)],
        l::SignatureKind::Global,
    )?;
    fmt_decl_with_decl_modifiers(m, decl_modifiers, binder)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structImplicitBinder",
    decl = "Lean.Fmt.fmtStructImplicitBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:442"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructImplicitBinder", boxed)]
pub fn fmt_struct_implicit_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_IMPLICIT_BINDER.get()))?;
        struct_bracketed_binder(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structInstBinder",
    decl = "Lean.Fmt.fmtStructInstBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:455"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInstBinder", boxed)]
pub fn fmt_struct_inst_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_INST_BINDER.get()))?;
        struct_bracketed_binder(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structSimpleBinder",
    decl = "Lean.Fmt.fmtStructSimpleBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:468"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructSimpleBinder", boxed)]
pub fn fmt_struct_simple_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_SIMPLE_BINDER.get()))?;
        let decl_modifiers = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let sig = opt_decl_sig(&stx, 2)?;
        let tactic_or_default = opt_of(&stx, 3, None)?;
        let binder = fmt_binder(
            m,
            &[],
            &[id],
            &sig.binders,
            sig.type_ascription_tk_q,
            sig.type_q,
            tactic_or_default,
            &[],
            l::SignatureKind::Global,
        )?;
        fmt_decl_with_decl_modifiers(m, decl_modifiers, binder)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.structure",
    decl = "Lean.Fmt.fmtStructure",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:478"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructure", boxed)]
pub fn fmt_structure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCTURE.get()))?;
        let decl_id = arg_of(&stx, 1, K_DECL_ID.get())?;
        let sig = opt_decl_sig(&stx, 2)?;
        let extends = opt_of(&stx, 3, Some(K_EXTENDS.get()))?;
        // `where` and `:=` are both bound by the anti-quotation of the separator.
        let (sep_tk, struct_ctor, struct_fields) = match opt_group(&stx, 4, 3)? {
            Some(g) => {
                let struct_ctor = opt_of(&g, 1, Some(K_STRUCT_CTOR.get()))?;
                let struct_fields = arg_of(&g, 2, K_STRUCT_FIELDS.get())?;
                (
                    Some(arg(&g, 0)),
                    struct_ctor,
                    Some(args(&arg(&struct_fields, 0))),
                )
            }
            None => (None, None, None),
        };
        let opt_deriving = arg_of(&stx, 5, K_OPT_DERIVING.get())?;
        fmt_structure_like(
            m,
            arg(&stx, 0),
            decl_id,
            &sig.binders,
            sig.type_ascription_tk_q,
            sig.type_q,
            extends,
            sep_tk,
            struct_ctor,
            struct_fields.as_deref(),
            opt_deriving,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.declaration",
    decl = "Lean.Fmt.fmtDeclaration",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:496"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclaration", boxed)]
pub fn fmt_declaration(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARATION.get()))?;
        let decl_modifiers = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let decl = fmt(m, arg(&stx, 1))?;
        fmt_decl_with_decl_modifiers(m, decl_modifiers, decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.eraseAttr",
    decl = "Lean.Fmt.fmtEraseAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:503"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEraseAttr", boxed)]
pub fn fmt_erase_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ERASE_ATTR.get()))?;
        let attr_name = arg_of(&stx, 1, K_IDENT.get())?;
        let minus_tk = fmt(m, arg(&stx, 0))?;
        let attr_name = fmt(m, attr_name)?;
        Ok(l::prefix_operator(
            minus_tk,
            attr_name,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.attribute",
    decl = "Lean.Fmt.fmtAttributeCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:511"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAttributeCmd", boxed)]
pub fn fmt_attribute_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ATTRIBUTE.get()))?;
        let attribute_tk = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let attrs = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let decl_ids = fmt_array(m, &args(&arg(&stx, 4)))?;
        let attr_body = l::collection(lb_tk, ",", attrs, rb_tk, l::ArrayLitFormat::default());
        let decl_ids = l::fill(&decl_ids);
        Ok(l::blocks(
            &[attribute_tk.into(), attr_body.into(), decl_ids.into()],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.section",
    decl = "Lean.Fmt.fmtSection",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:525"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSection", boxed)]
pub fn fmt_section(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SECTION.get()))?;
        // `@[expose] public noncomputable meta` is a `sectionHeader` node.
        let header = arg_of(&stx, 0, K_SECTION_HEADER.get())?;
        let (expose_lb_tk, expose_tk, expose_rb_tk) = match opt_group(&header, 0, 3)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1)), Some(arg(&g, 2))),
            None => (None, None, None),
        };
        let public_tk = opt_of(&header, 1, None)?;
        let noncomputable_tk = opt_of(&header, 2, None)?;
        let meta_tk = opt_of(&header, 3, None)?;
        let id = opt_of(&stx, 2, None)?;
        let expose_lb_tk = fmt_opt(m, expose_lb_tk)?;
        let expose_tk = fmt_opt(m, expose_tk)?;
        let expose_rb_tk = fmt_opt(m, expose_rb_tk)?;
        let public_tk = fmt_opt(m, public_tk)?;
        let noncomputable_tk = fmt_opt(m, noncomputable_tk)?;
        let meta_tk = fmt_opt(m, meta_tk)?;
        let section_tk = fmt(m, arg(&stx, 1))?;
        let expose_attribute = l::bracketed(
            expose_lb_tk,
            expose_tk,
            expose_rb_tk,
            l::BracketFormat::dense(),
        );
        let tks = l::spaced_atomic(&[public_tk, noncomputable_tk, meta_tk, section_tk]);
        let id = fmt_opt(m, id)?;
        let section_decl = pseudo_app(&[tks, id]);
        Ok(l::horizontal_or_vertical(
            &[expose_attribute, section_decl],
            true,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.namespace",
    decl = "Lean.Fmt.fmtNamespace",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:543"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNamespace", boxed)]
pub fn fmt_namespace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NAMESPACE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.end",
    decl = "Lean.Fmt.fmtEnd",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:551"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEnd", boxed)]
pub fn fmt_end(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_END.get()))?;
        // `$[$id?:ident]?` is a group of the identifier and an empty null node.
        let id = match opt_group(&stx, 1, 2)? {
            Some(g) => {
                let id = arg_of(&g, 0, K_IDENT.get())?;
                check(matches_null(&arg(&g, 1), 0))?;
                Some(id)
            }
            None => None,
        };
        let end_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt_opt(m, id)?;
        Ok(pseudo_app(&[end_tk, id]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.variable",
    decl = "Lean.Fmt.fmtVariable",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:559"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtVariable", boxed)]
pub fn fmt_variable(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VARIABLE.get()))?;
        let visibility = opt_of(&stx, 0, None)?;
        let signature = fmt_global_signature(m, arg(&stx, 1), &args(&arg(&stx, 2)), None, None)?;
        fmt_decl_with_modifiers(m, None, None, &[visibility], signature)
    })
}

/// `set_option%$setOptionTk $optionId:ident $optionValue`, whose argument 2 is an empty null
/// node: the option's pseudo-application.
fn set_option(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let set_option_tk = fmt(m, arg(stx, 0))?;
    let option_id = fmt(m, arg(stx, 1))?;
    let option_value = fmt(m, arg(stx, 3))?;
    Ok(pseudo_app(&[set_option_tk, option_id, option_value]))
}

/// Checks the identifier and the empty null node of a `set_option`.
fn check_set_option(stx: &Syntax) -> R<()> {
    check(is_of_kind(&arg(stx, 1), K_IDENT.get()))?;
    check(matches_null(&arg(stx, 2), 0))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.set_option",
    decl = "Lean.Fmt.fmtSetOption",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:567"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSetOption", boxed)]
pub fn fmt_set_option(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SET_OPTION.get()))?;
        check_set_option(&stx)?;
        set_option(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.in",
    decl = "Lean.Fmt.fmtIn",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:576"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIn", boxed)]
pub fn fmt_in(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IN.get()))?;
        let cmd1 = fmt(m, arg(&stx, 0))?;
        let in_tk = fmt(m, arg(&stx, 1))?;
        let cmd2 = fmt(m, arg(&stx, 2))?;
        Ok(l::lines(&[l::spaced_atomic(&[cmd1, in_tk]), cmd2]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.universe",
    decl = "Lean.Fmt.fmtUniverse",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:585"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUniverse", boxed)]
pub fn fmt_universe(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNIVERSE.get()))?;
        keyword_applied_to_all(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.export",
    decl = "Lean.Fmt.fmtExport",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:593"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExport", boxed)]
pub fn fmt_export(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXPORT.get()))?;
        let namespace_id = arg_of(&stx, 1, K_IDENT.get())?;
        let export_tk = fmt(m, arg(&stx, 0))?;
        let namespace_id = fmt(m, namespace_id)?;
        let lb_tk = fmt(m, arg(&stx, 2))?;
        let exported_ids = fmt_array(m, &args(&arg(&stx, 3)))?;
        let rb_tk = fmt(m, arg(&stx, 4))?;
        let exported_ids = l::fill(&exported_ids);
        let exported = l::parens(lb_tk, exported_ids, rb_tk);
        Ok(pseudo_app(&[export_tk, namespace_id, exported]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.init_quot",
    decl = "Lean.Fmt.fmtInitQuot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:607"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInitQuot", boxed)]
pub fn fmt_init_quot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.addDocString",
    decl = "Lean.Fmt.fmtAddDocString",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:610"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAddDocString", boxed)]
pub fn fmt_add_doc_string(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ADD_DOC_STRING.get()))?;
        let doc_comment = arg_of(&stx, 0, K_DOC_COMMENT.get())?;
        let id = arg_of(&stx, 2, K_IDENT.get())?;
        let doc_comment = fmt(m, doc_comment)?;
        let add_decl_doc_tk = fmt(m, arg(&stx, 1))?;
        let id = fmt(m, id)?;
        let add_decl_doc = pseudo_app(&[add_decl_doc_tk, id]);
        Ok(l::lines(&[doc_comment, add_decl_doc]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.deriving",
    decl = "Lean.Fmt.fmtDeriving",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:621"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeriving", boxed)]
pub fn fmt_deriving(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DERIVING.get()))?;
        let noncomputable_tk = opt_of(&stx, 1, None)?;
        let deriving_tk = fmt(m, arg(&stx, 0))?;
        let noncomputable_tk = fmt_opt(m, noncomputable_tk)?;
        let instance_tk = fmt(m, arg(&stx, 2))?;
        let classes = fmt_tsep_array(m, &args(&arg(&stx, 3)))?;
        let for_tk = fmt(m, arg(&stx, 4))?;
        let terms = fmt_tsep_array(m, &args(&arg(&stx, 5)))?;
        let tks = l::spaced_atomic(&[deriving_tk, noncomputable_tk, instance_tk]);
        let lhs = l::keyword_prefixed_sep_fill(
            tks,
            ",",
            classes,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        );
        let r#for = l::keyword_prefixed_sep_fill(
            for_tk,
            ",",
            terms,
            l::KeywordPrefixedSepFillFormat::Sticky,
        );
        Ok(pseudo_app(&[lhs, r#for]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.openRenamingItem",
    decl = "Lean.Fmt.fmtOpenRenamingItem",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:638"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOpenRenamingItem", boxed)]
pub fn fmt_open_renaming_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OPEN_RENAMING_ITEM.get()))?;
        let from_decl = arg_of(&stx, 0, K_IDENT.get())?;
        let to_decl = arg_of(&stx, 2, K_IDENT.get())?;
        let from_decl = fmt(m, from_decl)?;
        let arrow_tk = fmt(m, arg(&stx, 1))?;
        let to_decl = fmt(m, to_decl)?;
        Ok(l::infix_operator(
            &[from_decl, arrow_tk, to_decl],
            l::InfixOperatorFormat::dense(),
        ))
    })
}

/// `open <decl>` before `id`: the pseudo-application of the `open` keyword and the namespace.
fn open_lhs(m: &mut FmtM<'_>, open_tk: Syntax, decl: &Syntax) -> R<TaggedDoc> {
    let open_tk = fmt(m, open_tk)?;
    let id = fmt(m, arg(decl, 0))?;
    Ok(pseudo_app(&[open_tk, id]))
}

/// `fmtOpenDecl`: formats `open <decl>`.
pub fn fmt_open_decl(m: &mut FmtM<'_>, open_tk: Syntax, decl: Syntax) -> R<TaggedDoc> {
    if is_of_kind(&decl, K_OPEN_HIDING.get()) {
        check(is_of_kind(&arg(&decl, 0), K_IDENT.get()))?;
        let lhs = open_lhs(m, open_tk, &decl)?;
        let hiding_tk = fmt(m, arg(&decl, 1))?;
        let hidden_decls = fmt_array(m, &args(&arg(&decl, 2)))?;
        let hidden_decls = l::fill(&hidden_decls);
        let hiding = l::keyword_prefixed_term(
            hiding_tk,
            hidden_decls,
            l::KeywordPrefixedTermFormat::Sticky,
        );
        return Ok(pseudo_app(&[lhs, hiding]));
    }
    if is_of_kind(&decl, K_OPEN_RENAMING.get()) {
        check(is_of_kind(&arg(&decl, 0), K_IDENT.get()))?;
        let lhs = open_lhs(m, open_tk, &decl)?;
        let renaming_tk = fmt(m, arg(&decl, 1))?;
        let items = fmt_tsep_array(m, &args(&arg(&decl, 2)))?;
        let items = l::sep_array(
            ",",
            items,
            &l::SepArrayFormat::JoinUsingSep {
                after_elem: None,
                after_sep: Some(p::nl()),
                trailing_sep: l::TrailingSep::ExcludeTrailingSep,
            },
        );
        let renaming =
            l::keyword_prefixed_term(renaming_tk, items, l::KeywordPrefixedTermFormat::Sticky);
        return Ok(pseudo_app(&[lhs, renaming]));
    }
    if is_of_kind(&decl, K_OPEN_ONLY.get()) {
        check(is_of_kind(&arg(&decl, 0), K_IDENT.get()))?;
        let open_tk = fmt(m, open_tk)?;
        let id = fmt(m, arg(&decl, 0))?;
        let lb_tk = fmt(m, arg(&decl, 1))?;
        let decls = fmt_array(m, &args(&arg(&decl, 2)))?;
        let rb_tk = fmt(m, arg(&decl, 3))?;
        let decls = l::fill(&decls);
        let bracketed_decls = l::parens(lb_tk, decls, rb_tk);
        return Ok(pseudo_app(&[open_tk, id, bracketed_decls]));
    }
    if is_of_kind(&decl, K_OPEN_SIMPLE.get()) {
        let open_tk = fmt(m, open_tk)?;
        let ids = fmt_array(m, &args(&arg(&decl, 0)))?;
        let mut terms = vec![open_tk];
        terms.extend(ids);
        return Ok(pseudo_app(&terms));
    }
    check(is_of_kind(&decl, K_OPEN_SCOPED.get()))?;
    let open_tk = fmt(m, open_tk)?;
    let scoped_tk = fmt(m, arg(&decl, 0))?;
    let tks = l::spaced_atomic(&[open_tk, scoped_tk]);
    let ids = fmt_array(m, &args(&arg(&decl, 1)))?;
    let mut terms = vec![tks];
    terms.extend(ids);
    Ok(pseudo_app(&terms))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.open",
    decl = "Lean.Fmt.fmtOpen",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:689"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOpen", boxed)]
pub fn fmt_open(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OPEN.get()))?;
        fmt_open_decl(m, arg(&stx, 0), arg(&stx, 1))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.open",
    decl = "Lean.Fmt.fmtTermOpen",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:694"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermOpen", boxed)]
pub fn fmt_term_open(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_OPEN.get()))?;
        let open_decl = fmt_open_decl(m, arg(&stx, 0), arg(&stx, 1))?;
        let in_tk = fmt(m, arg(&stx, 2))?;
        let body = fmt(m, arg(&stx, 3))?;
        Ok(l::keyword_separated(
            open_decl,
            in_tk,
            body,
            non_flattening(false),
        ))
    })
}

/// The `in`-scoped tactic sequence `<lhs> in <tacs>`, indented or dedented.
fn pseudo_dedented_in(lhs: TaggedDoc, in_tk: TaggedDoc, tacs: TaggedDoc) -> TaggedDoc {
    let indented_variant = l::keyword_separated(
        lhs.clone(),
        in_tk.clone(),
        tacs.clone(),
        non_flattening(true),
    );
    let dedented_variant = l::keyword_separated(lhs, in_tk, tacs, non_flattening(false));
    p::pseudo_dedented(indented_variant, dedented_variant)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.open",
    decl = "Lean.Fmt.fmtTacticOpen",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:704"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticOpen", boxed)]
pub fn fmt_tactic_open(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_OPEN.get()))?;
        let tacs = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        let open_decl = fmt_open_decl(m, arg(&stx, 0), arg(&stx, 1))?;
        let in_tk = fmt(m, arg(&stx, 2))?;
        let tacs = fmt(m, tacs)?;
        Ok(pseudo_dedented_in(open_decl, in_tk, tacs))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.set_option",
    decl = "Lean.Fmt.fmtTermSetOption",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:717"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermSetOption", boxed)]
pub fn fmt_term_set_option(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_SET_OPTION.get()))?;
        check_set_option(&stx)?;
        let set_option = set_option(m, &stx)?;
        let in_tk = fmt(m, arg(&stx, 4))?;
        let body = fmt(m, arg(&stx, 5))?;
        Ok(pseudo_dedented_in(set_option, in_tk, body))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.set_option",
    decl = "Lean.Fmt.fmtTacticSetOption",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:737"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticSetOption", boxed)]
pub fn fmt_tactic_set_option(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_SET_OPTION.get()))?;
        check_set_option(&stx)?;
        let tacs = arg_of(&stx, 5, K_TACTIC_SEQ.get())?;
        let set_option = set_option(m, &stx)?;
        let in_tk = fmt(m, arg(&stx, 4))?;
        let tacs = fmt(m, tacs)?;
        Ok(pseudo_dedented_in(set_option, in_tk, tacs))
    })
}
#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.exit",
    decl = "Lean.Fmt.fmtExit",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:757"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExit", boxed)]
pub fn fmt_exit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.where",
    decl = "Lean.Fmt.fmtWhereCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:760"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWhereCmd", boxed)]
pub fn fmt_where_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.version",
    decl = "Lean.Fmt.fmtVersion",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:763"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtVersion", boxed)]
pub fn fmt_version(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.dumpAsyncEnvState",
    decl = "Lean.Fmt.fmtDumpAsyncEnvState",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:766"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDumpAsyncEnvState", boxed)]
pub fn fmt_dump_async_env_state(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.showDeprecatedModules",
    decl = "Lean.Fmt.fmtShowDeprecatedModules",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:769"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtShowDeprecatedModules", boxed)]
pub fn fmt_show_deprecated_modules(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.unlock_limits",
    decl = "Lean.Fmt.fmtUnlockLimits",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:772"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnlockLimits", boxed)]
pub fn fmt_unlock_limits(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.import",
    decl = "Lean.Fmt.fmtImport",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:775"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtImport", boxed)]
pub fn fmt_import(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.checkAssertions",
    decl = "Lean.Fmt.fmtCheckAssertions",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:778"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCheckAssertions", boxed)]
pub fn fmt_check_assertions(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK_ASSERTIONS.get()))?;
        let bang_tk = opt_of(&stx, 1, None)?;
        let check_assertions_tk = fmt(m, arg(&stx, 0))?;
        let bang_tk = fmt_opt(m, bang_tk)?;
        Ok(l::atomic(&[check_assertions_tk, bang_tk]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.precheckedQuot",
    decl = "Lean.Fmt.fmtTermPrecheckedQuot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:786"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermPrecheckedQuot", boxed)]
pub fn fmt_term_prechecked_quot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.check",
    decl = "Lean.Fmt.fmtCheck",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:789"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCheck", boxed)]
pub fn fmt_check(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.check_failure",
    decl = "Lean.Fmt.fmtCheckFailure",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:797"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCheckFailure", boxed)]
pub fn fmt_check_failure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK_FAILURE.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.importPath",
    decl = "Lean.Fmt.fmtImportPath",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:805"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtImportPath", boxed)]
pub fn fmt_import_path(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IMPORT_PATH.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.assertNotExists",
    decl = "Lean.Fmt.fmtAssertNotExists",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:813"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAssertNotExists", boxed)]
pub fn fmt_assert_not_exists(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ASSERT_NOT_EXISTS.get()))?;
        keyword_applied_to_all(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.assertNotImported",
    decl = "Lean.Fmt.fmtAssertNotImported",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:821"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAssertNotImported", boxed)]
pub fn fmt_assert_not_imported(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ASSERT_NOT_IMPORTED.get()))?;
        keyword_applied_to_all(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.eval",
    decl = "Lean.Fmt.fmtEval",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:829"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEval", boxed)]
pub fn fmt_eval(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EVAL.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.evalBang",
    decl = "Lean.Fmt.fmtEvalBang",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:837"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEvalBang", boxed)]
pub fn fmt_eval_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EVAL_BANG.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.synth",
    decl = "Lean.Fmt.fmtSynth",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:845"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSynth", boxed)]
pub fn fmt_synth(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYNTH.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.print",
    decl = "Lean.Fmt.fmtPrint",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:853"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrint", boxed)]
pub fn fmt_print(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRINT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.genInjectiveTheorems",
    decl = "Lean.Fmt.fmtGenInjectiveTheorems",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:861"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGenInjectiveTheorems", boxed)]
pub fn fmt_gen_injective_theorems(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GEN_INJECTIVE_THEOREMS.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.include",
    decl = "Lean.Fmt.fmtInclude",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:870"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInclude", boxed)]
pub fn fmt_include(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INCLUDE.get()))?;
        keyword_applied_to_all(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.omit",
    decl = "Lean.Fmt.fmtOmit",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:878"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOmit", boxed)]
pub fn fmt_omit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OMIT.get()))?;
        keyword_applied_to_all(m, &stx)
    })
}

/// `#print%$printTk <kw>%$kwTk $id:ident`
fn print_keyword(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    check(is_of_kind(&arg(stx, 2), K_IDENT.get()))?;
    let print_tk = fmt(m, arg(stx, 0))?;
    let kw_tk = fmt(m, arg(stx, 1))?;
    let keywords = l::spaced_atomic(&[print_tk, kw_tk]);
    let id = fmt(m, arg(stx, 2))?;
    Ok(pseudo_app(&[keywords, id]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.printSig",
    decl = "Lean.Fmt.fmtPrintSig",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:886"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrintSig", boxed)]
pub fn fmt_print_sig(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRINT_SIG.get()))?;
        print_keyword(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.printAxioms",
    decl = "Lean.Fmt.fmtPrintAxioms",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:896"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrintAxioms", boxed)]
pub fn fmt_print_axioms(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRINT_AXIOMS.get()))?;
        print_keyword(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.printEqns",
    decl = "Lean.Fmt.fmtPrintEqns",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:906"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrintEqns", boxed)]
pub fn fmt_print_eqns(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRINT_EQNS.get()))?;
        print_keyword(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.printTacTags",
    decl = "Lean.Fmt.fmtPrintTacTags",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:917"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrintTacTags", boxed)]
pub fn fmt_print_tac_tags(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRINT_TAC_TAGS.get()))?;
        let print_tk = fmt(m, arg(&stx, 0))?;
        let tactic_tk = fmt(m, arg(&stx, 1))?;
        let tags_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::spaced_atomic(&[print_tk, tactic_tk, tags_tk]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.withExporting",
    decl = "Lean.Fmt.fmtWithExporting",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:927"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithExporting", boxed)]
pub fn fmt_with_exporting(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_EXPORTING.get()))?;
        let with_exporting_tk = fmt(m, arg(&stx, 0))?;
        let cmd = fmt(m, arg(&stx, 1))?;
        Ok(l::lines(&[with_exporting_tk, cmd]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.withWeakNamespace",
    decl = "Lean.Fmt.fmtWithWeakNamespace",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:935"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithWeakNamespace", boxed)]
pub fn fmt_with_weak_namespace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_WEAK_NAMESPACE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        let app = keyword_applied(m, &stx)?;
        let cmd = fmt(m, arg(&stx, 2))?;
        Ok(p::combine(vec![
            Component::with_sep_after(Some(app), Sep::wrapped(p::hard_nl(), p::nested)),
            Component::some(cmd),
        ]))
    })
}

/// The optional `(since := $since:str)` at argument `i` of `stx`: a group of 5 whose argument 3
/// is a string literal.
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

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.deprecatedSyntax",
    decl = "Lean.Fmt.fmtDeprecatedSyntax",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:946"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeprecatedSyntax", boxed)]
pub fn fmt_deprecated_syntax(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEPRECATED_SYNTAX.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let match_alts = opt_of(&stx, 4, Some(K_MATCH_ALTS.get()))?;
        let [lb_tk, since_tk, colon_eq_tk, since, rb_tk] = since_param(&stx, 3)?;
        let msg = opt_of(&stx, 2, Some(K_STR.get()))?;
        let deprecated_syntax_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, id)?;
        let msg = fmt_opt(m, msg)?;
        let since_param = fmt_named_argument_term_q(m, lb_tk, since_tk, colon_eq_tk, since, rb_tk)?;
        let match_alts = fmt_opt(m, match_alts)?;
        let signature = pseudo_app(&[deprecated_syntax_tk, id, msg, since_param]);
        Ok(l::match_declaration(signature, match_alts))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.deprecated_module",
    decl = "Lean.Fmt.fmtDeprecatedModule",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:961"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeprecatedModule", boxed)]
pub fn fmt_deprecated_module(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEPRECATED_MODULE.get()))?;
        let [lb_tk, since_tk, colon_eq_tk, since, rb_tk] = since_param(&stx, 2)?;
        let msg = opt_of(&stx, 1, Some(K_STR.get()))?;
        let deprecated_module_tk = fmt(m, arg(&stx, 0))?;
        let msg = fmt_opt(m, msg)?;
        let since_param = fmt_named_argument_term_q(m, lb_tk, since_tk, colon_eq_tk, since, rb_tk)?;
        Ok(pseudo_app(&[deprecated_module_tk, msg, since_param]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.docs_to_verso",
    decl = "Lean.Fmt.fmtDocsToVerso",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:972"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDocsToVerso", boxed)]
pub fn fmt_docs_to_verso(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DOCS_TO_VERSO.get()))?;
        let docs_to_verso_tk = fmt(m, arg(&stx, 0))?;
        let ids = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        Ok(l::keyword_prefixed_sep_fill(
            docs_to_verso_tk,
            ",",
            ids,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        ))
    })
}

/// `$[$docComment?:docComment]? <cmd>`: the command's lines after its optional doc comment, the
/// command being the pseudo-application of the syntax from argument 1 on.
fn doc_commented_cmd(m: &mut FmtM<'_>, stx: &Syntax, n: usize) -> R<TaggedDoc> {
    let doc_comment = opt_of(stx, 0, Some(K_DOC_COMMENT.get()))?;
    let doc_comment = fmt_opt(m, doc_comment)?;
    let mut terms = Vec::with_capacity(n);
    for i in 1..=n {
        terms.push(fmt(m, arg(stx, i))?);
    }
    let cmd = pseudo_app(&terms);
    Ok(l::lines(&[doc_comment, cmd]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.register_tactic_tag",
    decl = "Lean.Fmt.fmtRegisterTacticTag",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:980"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterTacticTag", boxed)]
pub fn fmt_register_tactic_tag(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_TACTIC_TAG.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_IDENT.get()))?;
        check(is_of_kind(&arg(&stx, 3), K_STR.get()))?;
        doc_commented_cmd(m, &stx, 3)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.tactic_extension",
    decl = "Lean.Fmt.fmtTacticExtension",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:993"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticExtension", boxed)]
pub fn fmt_tactic_extension(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_EXTENSION.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_IDENT.get()))?;
        doc_commented_cmd(m, &stx, 2)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.registerErrorExplanationStx",
    decl = "Lean.Fmt.fmtRegisterErrorExplanationStx",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:1004"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterErrorExplanationStx", boxed)]
pub fn fmt_register_error_explanation_stx(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_ERROR_EXPLANATION_STX.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_IDENT.get()))?;
        doc_commented_cmd(m, &stx, 3)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.recommended_spelling",
    decl = "Lean.Fmt.fmtRecommendedSpelling",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:1017"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRecommendedSpelling", boxed)]
pub fn fmt_recommended_spelling(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RECOMMENDED_SPELLING.get()))?;
        let spelling = arg_of(&stx, 2, K_STR.get())?;
        let notation_str = arg_of(&stx, 4, K_STR.get())?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let doc_comment = fmt_opt(m, doc_comment)?;
        let recommended_spelling_tk = fmt(m, arg(&stx, 1))?;
        let spelling = fmt(m, spelling)?;
        let lhs = pseudo_app(&[recommended_spelling_tk, spelling]);
        let for_tk = fmt(m, arg(&stx, 3))?;
        let notation_str = fmt(m, notation_str)?;
        let in_tk = fmt(m, arg(&stx, 5))?;
        let lb_tk = fmt(m, arg(&stx, 6))?;
        let ids = fmt_tsep_array(m, &args(&arg(&stx, 7)))?;
        let rb_tk = fmt(m, arg(&stx, 8))?;
        let for_notation =
            l::keyword_prefixed_term(for_tk, notation_str, l::KeywordPrefixedTermFormat::Sticky);
        let r#in = l::keyword_prefixed_collection(
            in_tk,
            lb_tk,
            ",",
            ids,
            rb_tk,
            l::ArrayLitFormat::default(),
        );
        let cmd = l::blocks(
            &[lhs.into(), for_notation.into(), r#in.into()],
            l::BlocksFormat::default(),
        );
        Ok(l::lines(&[doc_comment, cmd]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.initializeKeyword",
    decl = "Lean.Fmt.fmtInitializeKeyword",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:1039"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInitializeKeyword", boxed)]
pub fn fmt_initialize_keyword(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.initialize",
    decl = "Lean.Fmt.fmtInitialize",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:1042"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInitialize", boxed)]
pub fn fmt_initialize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INITIALIZE.get()))?;
        let decl_modifiers = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let kw = arg_of(&stx, 1, K_INITIALIZE_KEYWORD.get())?;
        // `$id?:ident :%$colonTk? $type?:term ←%$leftArrowTk?`: the colon and the type are a
        // `typeSpec` node.
        let (id, colon_tk, type_, left_arrow_tk) = match opt_group(&stx, 2, 3)? {
            Some(g) => {
                let id = arg_of(&g, 0, K_IDENT.get())?;
                let spec = arg_of(&g, 1, K_TYPE_SPEC.get())?;
                (
                    Some(id),
                    Some(arg(&spec, 0)),
                    Some(arg(&spec, 1)),
                    Some(arg(&g, 2)),
                )
            }
            None => (None, None, None, None),
        };
        let kw = fmt(m, kw)?;
        let id = fmt_opt(m, id)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let left_arrow_tk = fmt_opt(m, left_arrow_tk)?;
        let do_seq = fmt(m, arg(&stx, 3))?;
        let decl = if p::is_always_empty(&left_arrow_tk) {
            l::keyword_prefixed_seq(kw, do_seq, l::KeywordPrefixedSeqFormat::NonSticky)
        } else {
            let signature = l::global_signature(&[kw, id], &[], colon_tk, type_);
            l::assignment_declaration(signature, left_arrow_tk, do_seq, false)
        };
        fmt_decl_with_decl_modifiers(m, decl_modifiers, decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.mutual",
    decl = "Lean.Fmt.fmtMutual",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:1062"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMutual", boxed)]
pub fn fmt_mutual(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MUTUAL.get()))?;
        let mut elems = vec![arg(&stx, 0)];
        elems.extend(args(&arg(&stx, 1)));
        elems.push(arg(&stx, 2));
        fmt_array_with_retained_intermediate_newlines_and_comments(m, &elems)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.quot",
    decl = "Lean.Fmt.fmtCommandQuot",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Command.lean:1069"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCommandQuot", boxed)]
pub fn fmt_command_quot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}
