//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Basic.lean`
//! (Copyright Lean FRO, Apache 2.0): `FmtM.run`, core formatting dispatch (`fmt`, `fmt?`,
//! `fmtArray`, `fmtSepArray`, `fmtTSepArray`, `fmtAtomic`, `fmtRaw`), derived operator/atomic
//! formatters, conditional/quantifier chaining, retained newlines/comments helpers,
//! `resolveChoiceNodes`, and `builtin_initialize` provider/comment-collector registrations.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use crate::fmt::attribute::{
    self, CONDITIONAL_FMT_ATTRIBUTE, FMT_ATTRIBUTE, INFIX_FMT_ATTRIBUTE, QUANTIFIER_FMT_ATTRIBUTE,
    add_builtin_comment_collector, add_builtin_fmt_provider, get_fmt_providers, keyed_fmt_provider,
};
use crate::fmt::comments::{
    self, collector_trailing_comments, comment_render, parse_comments_sub, substring_bounds,
};
use crate::fmt::core_basic::{self as cb, FmtDoc};
use crate::fmt::error::{R, malformed_input_syntax, partial_formatter};
use crate::fmt::layouts::{
    self, ElseIf, InfixOperatorFormat, PostfixOperatorFormat, PrefixOperatorFormat, QuantifierHead,
    SepArrayFormat, TrailingSep,
};
use crate::fmt::primitives::{
    self as p, SepArray, empty, failure, free, hard_nl, is_raw_fallback, join, mark_multi_line_raw,
    mk_raw_fallback, nested, one_of, tag, tagged_node, tagged_raw, tagged_text, tagged_whitespace,
    text, untagged,
};
use crate::fmt::range_tree::{bin_search_rightmost, range_start, range_stop};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{
    Except, ExceptApi as _, Name, NameView, PosRaw, PosRawApi as _, SourceInfoView, SubstringRaw,
    SubstringRawApi as _, Syntax, SyntaxView, TSyntaxApi as _,
};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::position::FileMapApi as _;
use lean_types::lean::declaration::ConstantValApi as _;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::fmt::fmt_m::attribute::{
    BacktrackableState, BacktrackableStateApi as _, Comment, CommentApi as _,
    Context as FmtContext, ContextApi as _, InfixOperation, InfixOperationApi as _,
    InfixOperationPrecs, InfixOperationPrecsApi as _, Kind as CommentKind, MissingChoiceResolution,
    MissingChoiceResolutionApi as _, MissingFormatter, MissingFormatterApi as _, PartialFormatter,
    PartialFormatterApi as _, Placement as CommentPlacement, QuantifierBindersView,
    QuantifierHeadComponents, QuantifierHeadComponentsApi as _, State as FmtState, StateApi as _,
    TaggedDoc, TaggedDocApi as _, Whitespace as CommentWhitespace,
};
use lean_types::lean::fmt::fmt_m::error::Error as FmtError;
use lean_types::lean::fmt::fmt_m::line_info::{SyntaxLineInfo, SyntaxLineInfoApi as _};
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::lean_std::data::hash_set::basic::{HashSet as LHashSet, HashSetApi as _};
use lean_types::monad::FmtM;
use lean_types::{ListApi as _, Option as LOption, OptionApi as _, Prod, ProdApi as _};
use slean_rt::containers::hash_map::HashMapExt;
use std::collections::HashMap;

crate::static_name! {
    N_CHOICE = "choice";
    N_PARSER_DESCR = "Lean.ParserDescr";
    N_TRAILING_PARSER_DESCR = "Lean.TrailingParserDescr";
    N_ANDTHEN = "andthen";
    N_ORELSE = "orelse";
    N_TERM = "term";
    N_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    N_TACTIC_SEQ_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented";
    N_FMT_CHOICE_NODE = "Lean.Fmt.fmtChoiceNode";
    N_FMT_ATOMIC = "Lean.Fmt.fmtAtomic";
    N_FMT_INFIX = "Lean.Fmt.fmtInfixOperator";
    N_FMT_PREFIX = "Lean.Fmt.fmtPrefixOperator";
    N_FMT_POSTFIX = "Lean.Fmt.fmtPostfixOperator";
}

// ---- Basic syntax & string helpers ----

pub fn pos_usize(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().unwrap_or(0) as usize
}

fn pos_raw(b: usize) -> PosRaw {
    PosRaw::mk(Nat::from_u64(b as u64))
}

pub fn syntax_head_token(stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Missing => None,
        SyntaxView::Atom { .. } | SyntaxView::Ident { .. } => Some(stx.clone()),
        SyntaxView::Node { args, .. } => {
            for a in args.iter() {
                if let Some(t) = syntax_head_token(a) {
                    return Some(t);
                }
            }
            None
        }
    }
}

pub fn syntax_tail_token(stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Missing => None,
        SyntaxView::Atom { .. } | SyntaxView::Ident { .. } => Some(stx.clone()),
        SyntaxView::Node { args, .. } => {
            let v: Vec<&Syntax> = args.iter().collect();
            for a in v.into_iter().rev() {
                if let Some(t) = syntax_tail_token(a) {
                    return Some(t);
                }
            }
            None
        }
    }
}

pub fn syntax_pos_q(stx: &Syntax) -> Option<usize> {
    slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .map(pos_usize)
}

pub fn syntax_tail_pos_q(stx: &Syntax) -> Option<usize> {
    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false)
        .get()
        .map(pos_usize)
}

fn token_leading(tk: &Syntax) -> Option<SubstringRaw> {
    let info = match tk.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => info,
        _ => return None,
    };
    match info.view() {
        SourceInfoView::Original { leading, .. } => Some(leading.clone()),
        _ => None,
    }
}

fn token_trailing(tk: &Syntax) -> Option<SubstringRaw> {
    let info = match tk.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => info,
        _ => return None,
    };
    match info.view() {
        SourceInfoView::Original { trailing, .. } => Some(trailing.clone()),
        _ => None,
    }
}

fn deindent(s: &str, num_spaces: usize) -> String {
    s.split('\n')
        .map(|line| {
            let mut l = line;
            let mut rem = num_spaces;
            while rem > 0 {
                if let Some(rest) = l.strip_prefix(' ') {
                    l = rest;
                    rem -= 1;
                } else {
                    break;
                }
            }
            l
        })
        .collect::<Vec<_>>()
        .join("\n")
}

pub fn token_doc(token: &str) -> FmtDoc {
    if !token.contains('\n') {
        cb::doc_text(LString::new(token))
    } else {
        let lines: Vec<FmtDoc> = token
            .split('\n')
            .map(|p| cb::doc_text(LString::new(p)))
            .collect();
        cb::doc_unindented(false, cb::doc_join_using(&cb::doc_hard_nl(), &lines))
    }
}

// ---- FmtM.run ----

pub fn default_fmt_state() -> FmtState {
    // ShareCommon.State is unused on our Rust-native path (Doc.preprocess does O(1) hash-consing),
    // so an empty placeholder object suffices when initializing State in Rust.
    FmtState::mk(
        BacktrackableState::mk(HashMapExt::empty()),
        Obj::boxed(0),
        Nat::from_u64(p::FIRST_SYNTAX_TAG_ID),
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
    )
}

/// Run a `FmtM` computation, returning `(value, final_state)` or `FmtError`.
pub fn fmt_m_run<T>(ctx: &FmtContext, f: impl FnOnce(&mut FmtM<'_>) -> R<T>) -> R<(T, FmtState)> {
    let mut m = FmtM::new(ctx, default_fmt_state());
    let val = f(&mut m)?;
    Ok((val, m.take_state()))
}

// ---- LineInfo queries in FmtM ----

pub use crate::fmt::primitives::get_stx_arg_bang;

pub fn get_line_info_bang(m: &FmtM<'_>, pos: usize) -> SyntaxLineInfo {
    let lis: Vec<SyntaxLineInfo> = m.ctx().line_infos().iter().cloned().collect();
    let (_, li) = bin_search_rightmost(&lis, &pos, |l| pos_usize(l.start_pos()), |a, b| a < b)
        .expect("getLineInfo!: pos in range");
    li.clone()
}

pub fn get_line_infos(m: &FmtM<'_>, pos: usize, tail_pos: usize) -> Vec<SyntaxLineInfo> {
    let lis: Vec<SyntaxLineInfo> = m.ctx().line_infos().iter().cloned().collect();
    let (s_idx, _) = bin_search_rightmost(&lis, &pos, |l| pos_usize(l.start_pos()), |a, b| a < b)
        .expect("getLineInfos: start");
    let (e_idx, _) =
        bin_search_rightmost(&lis, &tail_pos, |l| pos_usize(l.start_pos()), |a, b| a < b)
            .expect("getLineInfos: end");
    lis[s_idx..=e_idx].to_vec()
}

pub fn get_next_line_info_q(m: &FmtM<'_>, pos: usize) -> Option<SyntaxLineInfo> {
    let lis: Vec<SyntaxLineInfo> = m.ctx().line_infos().iter().cloned().collect();
    let (idx, _) = bin_search_rightmost(&lis, &pos, |l| pos_usize(l.start_pos()), |a, b| a < b)?;
    lis.get(idx + 1).cloned()
}

// ---- Whitespace formatting helpers ----

pub fn fmt_leading_whitespace(
    m: &mut FmtM<'_>,
    stx: &Syntax,
    f: impl FnOnce(&mut FmtM<'_>, &Syntax, &SubstringRaw) -> R<Vec<(TaggedDoc, Option<Range>)>>,
) -> R<TaggedDoc> {
    let Some(tk) = syntax_head_token(stx) else {
        return Ok(empty());
    };
    let Some(leading) = token_leading(&tk) else {
        return Ok(empty());
    };
    let pieces = f(m, &tk, &leading)?;
    let mut out = Vec::with_capacity(pieces.len());
    for (d, r_opt) in pieces {
        match r_opt {
            None => out.push(d),
            Some(range) => {
                let meta = d.meta_data().clone();
                let t = tagged_whitespace(m, d.doc().clone(), range);
                out.push(t.with_meta_data(meta));
            }
        }
    }
    Ok(join(&out))
}

pub fn fmt_trailing_whitespace(
    m: &mut FmtM<'_>,
    stx: &Syntax,
    f: impl FnOnce(&mut FmtM<'_>, &Syntax, &SubstringRaw) -> R<Vec<(TaggedDoc, Option<Range>)>>,
) -> R<TaggedDoc> {
    let Some(tk) = syntax_tail_token(stx) else {
        return Ok(empty());
    };
    let Some(trailing) = token_trailing(&tk) else {
        return Ok(empty());
    };
    let pieces = f(m, &tk, &trailing)?;
    let mut out = Vec::with_capacity(pieces.len());
    for (d, r_opt) in pieces {
        match r_opt {
            None => out.push(d),
            Some(range) => {
                let meta = d.meta_data().clone();
                let t = tagged_whitespace(m, d.doc().clone(), range);
                out.push(t.with_meta_data(meta));
            }
        }
    }
    Ok(join(&out))
}

// ---- ParserDescr inspection (derived infix/prefix/postfix/atomic formatters) ----

/// `unsafe env.evalConst ParserDescr opts kind |>.toOption`: no type check, as the callers' guards
/// admit a trailing parser, whose type is `TrailingParserDescr`.
fn eval_parser_descr(env: &LeanEnvironment, opts: &Options, kind: &Name) -> Option<Obj> {
    let res = crate::env::environment::eval_const(env, opts, kind, true).into_obj();
    let c = res.ctor()?;
    if c.tag() == 1 {
        Some(c.field(0).clone())
    } else {
        None
    }
}

fn decl_type_is_parser_descr(env: &LeanEnvironment, kind: &Name, allow_trailing: bool) -> bool {
    let Some(ci) = crate::env::environment::find_q(env.clone(), kind.clone(), false)
        .get()
        .cloned()
    else {
        return false;
    };
    let cv = crate::data::vocab::declaration::to_constant_val(&ci);
    let ty = cv.r#type();
    crate::data::vocab::expr::is_const_of(ty, N_PARSER_DESCR.get())
        || (allow_trailing
            && crate::data::vocab::expr::is_const_of(ty, N_TRAILING_PARSER_DESCR.get()))
}

fn decl_type_is_trailing_parser_descr(env: &LeanEnvironment, kind: &Name) -> bool {
    let Some(ci) = crate::env::environment::find_q(env.clone(), kind.clone(), false)
        .get()
        .cloned()
    else {
        return false;
    };
    let cv = crate::data::vocab::declaration::to_constant_val(&ci);
    let ty = cv.r#type();
    crate::data::vocab::expr::is_const_of(ty, N_TRAILING_PARSER_DESCR.get())
}

// Lean.ParserDescr constructor tags (Init/Notation.lean):
// 0: const (n)
// 1: unary (n, p)
// 2: binary (n, p1, p2)
// 3: node (k, prec, p)
// 4: nodeWithAntiquot (n, k, p)
// 5: sepBy (p, sep, psep, allowTrailing)
// 6: sepBy1 (...)
// 7: trailingNode (k, prec, lhsPrec, p)
// 8: symbol (val)
// 9: nonReservedSymbol (val, includeIdent)
// 10: unicodeSymbol (val, asciiVal, preserveForPP)
// 11: parser (declName)
// 12: cat (catName, prec)

/// `ParserDescr`'s constructor tags: its constructors' indices in `Init.Prelude`.
mod pd {
    pub const CONST: u8 = 0;
    pub const UNARY: u8 = 1;
    pub const BINARY: u8 = 2;
    pub const NODE: u8 = 3;
    pub const TRAILING_NODE: u8 = 4;
    pub const SYMBOL: u8 = 5;
    pub const NON_RESERVED_SYMBOL: u8 = 6;
    pub const CAT: u8 = 7;
    pub const NODE_WITH_ANTIQUOT: u8 = 9;
    pub const UNICODE_SYMBOL: u8 = 12;
}

fn get_infix_operation_of_parser_descr_q(
    env: &LeanEnvironment,
    opts: &Options,
    kind: &Name,
) -> Option<InfixOperation> {
    if !decl_type_is_parser_descr(env, kind, true) {
        return None;
    }
    let descr = eval_parser_descr(env, opts, kind)?;
    let c = descr.ctor()?;
    if c.tag() != pd::TRAILING_NODE {
        return None;
    }
    // trailingNode _ prec lhsPrec inner
    let prec = Nat::cast_ref(c.field(1)).to_u64()?;
    let lhs_prec = Nat::cast_ref(c.field(2)).to_u64()?;
    let inner = c.field(3).ctor()?;
    if inner.tag() != pd::BINARY || Name::cast_ref(inner.field(0)) != N_ANDTHEN.get() {
        return None;
    }
    let p1 = inner.field(1).ctor()?;
    let p2 = inner.field(2).ctor()?;
    if p1.tag() != pd::SYMBOL {
        return None;
    }
    if p2.tag() != pd::CAT || Name::cast_ref(p2.field(0)) != N_TERM.get() {
        return None;
    }
    let rhs_prec = Nat::cast_ref(p2.field(1)).to_u64()?;
    let precs = LOption::some(InfixOperationPrecs::mk(
        Nat::from_u64(prec),
        Nat::from_u64(lhs_prec),
        Nat::from_u64(rhs_prec),
    ));
    let mk_op = |sparse: bool| {
        InfixOperation::mk(
            sparse,
            false,
            precs.clone(),
            LHashSet::mk(HashMapExt::empty()),
        )
    };
    if (prec == lhs_prec && lhs_prec + 1 == rhs_prec)
        || (prec == rhs_prec && lhs_prec == rhs_prec + 1)
    {
        return Some(mk_op(false));
    }
    if prec + 1 == lhs_prec && lhs_prec == rhs_prec {
        return Some(mk_op(true));
    }
    None
}

pub fn get_infix_operation_q(
    env: &LeanEnvironment,
    opts: &Options,
    kind: &Name,
) -> Option<InfixOperation> {
    let attr = lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute::<Obj>::from_obj(
        INFIX_FMT_ATTRIBUTE.get().clone(),
    );
    let entries = crate::env::keyed_decls_attribute::get_entries(&attr, env.clone(), kind);
    if let Some(head) = entries.iter().next() {
        use lean_types::lean::keyed_decls_attribute::AttributeEntryApi as _;
        return Some(InfixOperation::from_obj(head.value().clone()));
    }
    get_infix_operation_of_parser_descr_q(env, opts, kind)
}

fn has_prefix_formatter(env: &LeanEnvironment, opts: &Options, kind: &Name) -> bool {
    if !decl_type_is_parser_descr(env, kind, false) {
        return false;
    }
    let Some(descr) = eval_parser_descr(env, opts, kind) else {
        return false;
    };
    let Some(c) = descr.ctor() else {
        return false;
    };
    if c.tag() != pd::NODE {
        return false;
    }
    let prec = Nat::cast_ref(c.field(1));
    let Some(inner) = c.field(2).ctor() else {
        return false;
    };
    if inner.tag() != pd::BINARY || Name::cast_ref(inner.field(0)) != N_ANDTHEN.get() {
        return false;
    }
    let (Some(p1), Some(p2)) = (inner.field(1).ctor(), inner.field(2).ctor()) else {
        return false;
    };
    p1.tag() == pd::SYMBOL
        && p2.tag() == pd::CAT
        && Name::cast_ref(p2.field(0)) == N_TERM.get()
        && prec == Nat::cast_ref(p2.field(1))
}

fn has_postfix_formatter(env: &LeanEnvironment, opts: &Options, kind: &Name) -> bool {
    if !decl_type_is_trailing_parser_descr(env, kind) {
        return false;
    }
    let Some(descr) = eval_parser_descr(env, opts, kind) else {
        return false;
    };
    let Some(c) = descr.ctor() else {
        return false;
    };
    if c.tag() != pd::TRAILING_NODE {
        return false;
    }
    let prec = Nat::cast_ref(c.field(1));
    let lhs_prec = Nat::cast_ref(c.field(2));
    let Some(inner) = c.field(3).ctor() else {
        return false;
    };
    inner.tag() == pd::SYMBOL && prec == lhs_prec
}

const EMPTY_PARSER_ALIASES: &[&str] = &[
    "ws",
    "noWs",
    "linebreak",
    "colGt",
    "colGe",
    "colEq",
    "lineEq",
    "ppSpace",
    "ppLine",
    "ppHardSpace",
    "ppAllowUngrouped",
    "ppHardLineUnlessUngrouped",
];

const TRANSPARENT_PARSER_ALIASES: &[&str] = &[
    "atomic",
    "group",
    "patternIgnore",
    "withPosition",
    "withoutPosition",
    "withoutForbidden",
    "ppGroup",
    "ppRealGroup",
    "ppRealFill",
    "ppIndent",
    "ppDedent",
    "ppDedentIfGrouped",
];

fn simple_name_str(n: &Name) -> Option<&str> {
    match n.view() {
        NameView::Str { pre, str: s } if matches!(pre.view(), NameView::Anonymous) => {
            Some(s.as_str())
        }
        _ => None,
    }
}

fn is_atomic_parser_descr(descr: &Obj) -> bool {
    let Some(c) = descr.ctor() else {
        return false;
    };
    match c.tag() {
        pd::SYMBOL | pd::NON_RESERVED_SYMBOL | pd::UNICODE_SYMBOL => true,
        pd::CONST => simple_name_str(Name::cast_ref(c.field(0)))
            .is_some_and(|s| EMPTY_PARSER_ALIASES.contains(&s)),
        pd::UNARY => {
            simple_name_str(Name::cast_ref(c.field(0)))
                .is_some_and(|s| TRANSPARENT_PARSER_ALIASES.contains(&s))
                && is_atomic_parser_descr(c.field(1))
        }
        pd::BINARY => {
            let alias = Name::cast_ref(c.field(0));
            (alias == N_ANDTHEN.get() || alias == N_ORELSE.get())
                && is_atomic_parser_descr(c.field(1))
                && is_atomic_parser_descr(c.field(2))
        }
        pd::NODE | pd::NODE_WITH_ANTIQUOT => is_atomic_parser_descr(c.field(2)),
        _ => false,
    }
}

fn has_atomic_formatter(env: &LeanEnvironment, opts: &Options, kind: &Name) -> bool {
    if !decl_type_is_parser_descr(env, kind, false) {
        return false;
    }
    let Some(descr) = eval_parser_descr(env, opts, kind) else {
        return false;
    };
    // Trailing nodes are excluded: their syntax contains the operand preceding the operator.
    if descr.tag() == Some(pd::TRAILING_NODE) {
        return false;
    }
    is_atomic_parser_descr(&descr)
}

pub fn get_conditional_formatter_q(env: &LeanEnvironment, kind: &Name) -> Option<Obj> {
    let attr = lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute::<Obj>::from_obj(
        CONDITIONAL_FMT_ATTRIBUTE.get().clone(),
    );
    let entries = crate::env::keyed_decls_attribute::get_entries(&attr, env.clone(), kind);
    entries.iter().next().map(|head| {
        use lean_types::lean::keyed_decls_attribute::AttributeEntryApi as _;
        head.value().clone()
    })
}

pub fn get_quantifier_formatter_q(env: &LeanEnvironment, kind: &Name) -> Option<Obj> {
    let attr = lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute::<Obj>::from_obj(
        QUANTIFIER_FMT_ATTRIBUTE.get().clone(),
    );
    let entries = crate::env::keyed_decls_attribute::get_entries(&attr, env.clone(), kind);
    entries.iter().next().map(|head| {
        use lean_types::lean::keyed_decls_attribute::AttributeEntryApi as _;
        head.value().clone()
    })
}

// ---- Infix / Prefix / Postfix / Conditional / Quantifier formatters ----

fn precs_eq(a: &LOption<InfixOperationPrecs>, b: &LOption<InfixOperationPrecs>) -> bool {
    match (a.get(), b.get()) {
        (Some(x), Some(y)) => {
            x.prec() == y.prec() && x.lhs_prec() == y.lhs_prec() && x.rhs_prec() == y.rhs_prec()
        }
        (None, None) => true,
        _ => false,
    }
}

fn collect_infix_operator_chain(
    env: &LeanEnvironment,
    opts: &Options,
    op: &InfixOperation,
    stx: &Syntax,
) -> Vec<Syntax> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(stx);
    if args.len() != 3 {
        return vec![stx.clone()];
    }
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let op_q = get_infix_operation_q(env, opts, &kind);
    let same_prec = op.precs_q().get().is_some()
        && op_q
            .as_ref()
            .is_some_and(|o2| precs_eq(op.precs_q(), o2.precs_q()));
    let in_ext = op.extended_chain_kinds().inner().get(&kind).is_some();
    if !(same_prec || in_ext) {
        return vec![stx.clone()];
    }
    let v: Vec<Syntax> = args.iter().cloned().collect();
    if !matches!(v[1].view(), SyntaxView::Atom { .. }) {
        return vec![stx.clone()];
    }
    let mut out = collect_infix_operator_chain(env, opts, op, &v[0]);
    out.push(v[1].clone());
    out.extend(collect_infix_operator_chain(env, opts, op, &v[2]));
    out
}

pub fn fmt_infix_operator(m: &mut FmtM<'_>, op: InfixOperation, stx: Syntax) -> R<TaggedDoc> {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let ext = LHashSet::mk(
        op.extended_chain_kinds()
            .inner()
            .clone()
            .insert(kind, Obj::boxed(0)),
    );
    let op = op.with_extended_chain_kinds(ext);
    let env = m.ctx().env().clone();
    let opts = m.ctx().opts().clone();
    let chain_stx = collect_infix_operator_chain(&env, &opts, &op, &stx);
    let chain = fmt_array(m, &chain_stx)?;
    let format = if op.sparse() {
        InfixOperatorFormat::Sparse {
            hard_nested_first_operand: true,
            trailing_operator: false,
            spacing: true,
            aligned_operators: false,
            separate_final_operand: op.separate_final_operand(),
        }
    } else {
        InfixOperatorFormat::dense()
    };
    Ok(layouts::infix_operator(&chain, format))
}

#[lean_obj::lean_export("Lean.Fmt.fmtInfixOperator", boxed)]
pub fn fmt_infix_operator_export(
    op: InfixOperation,
    stx: Syntax,
    ctx: &FmtContext,
    st: FmtState,
) -> Obj {
    let mut m = FmtM::new(ctx, st);
    let r = fmt_infix_operator(&mut m, op, stx);
    m.result(r)
}

fn atom_is_ident_component(stx: &Syntax) -> bool {
    let val = match stx.view() {
        SyntaxView::Atom { val, .. } => val.clone(),
        _ => LString::new(""),
    };
    let escaped =
        slean_init::core_data::init::data::to_string::name::escape_part(val.clone(), false);
    match escaped.get() {
        None => true,
        Some(e) => e.as_bytes() == val.as_bytes(),
    }
}

pub fn fmt_prefix_operator(m: &mut FmtM<'_>, stx: Syntax) -> R<TaggedDoc> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(&stx);
    if args.len() != 2 {
        return Err(partial_formatter());
    }
    let op_stx = get_stx_arg_bang(&stx, 0)?;
    let op_ident = atom_is_ident_component(&op_stx);
    let op = fmt(m, op_stx)?;
    let operand = fmt(m, get_stx_arg_bang(&stx, 1)?)?;
    let format = if op_ident {
        PrefixOperatorFormat::WithSpacing
    } else {
        PrefixOperatorFormat::WithoutSpacingIfAtomic
    };
    Ok(layouts::prefix_operator(op, operand, format))
}

#[lean_obj::lean_export("Lean.Fmt.fmtPrefixOperator", boxed)]
pub fn fmt_prefix_operator_export(stx: &Syntax, ctx: &FmtContext, st: FmtState) -> Obj {
    let mut m = FmtM::new(ctx, st);
    let r = fmt_prefix_operator(&mut m, stx.clone());
    m.result(r)
}

pub fn fmt_postfix_operator(m: &mut FmtM<'_>, stx: Syntax) -> R<TaggedDoc> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(&stx);
    if args.len() != 2 {
        return Err(partial_formatter());
    }
    let operand = fmt(m, get_stx_arg_bang(&stx, 0)?)?;
    let op_stx = get_stx_arg_bang(&stx, 1)?;
    let op_ident = atom_is_ident_component(&op_stx);
    let op = fmt(m, op_stx)?;
    let format = if op_ident {
        PostfixOperatorFormat::WithSpacing
    } else {
        PostfixOperatorFormat::WithoutSpacing
    };
    Ok(layouts::postfix_operator(operand, op, format))
}

#[lean_obj::lean_export("Lean.Fmt.fmtPostfixOperator", boxed)]
pub fn fmt_postfix_operator_export(stx: &Syntax, ctx: &FmtContext, st: FmtState) -> Obj {
    let mut m = FmtM::new(ctx, st);
    let r = fmt_postfix_operator(&mut m, stx.clone());
    m.result(r)
}

/// Apply a Lean `FmtM` closure `f : Syntax → FmtM α` (arity 3: `stx, ctx, state -> EStateM.Result`).
fn run_fmt_m_closure(m: &mut FmtM<'_>, f: &Obj, stx: Syntax) -> R<Obj> {
    let st = m.take_state();
    let res = Closure::from_obj(f.clone()).apply(vec![
        stx.into_obj(),
        m.ctx().clone().into_obj(),
        st.into_obj(),
    ]);
    let c = res.ctor().expect("EStateM.Result");
    let new_st = FmtState::from_obj(c.field(1).clone());
    m.set_state(new_st);
    if c.tag() == 0 {
        Ok(c.field(0).clone())
    } else {
        Err(FmtError::from_obj(c.field(0).clone()))
    }
}

fn unwrap_single_tactic_seq(stx: Syntax) -> Syntax {
    // `(Parser.Tactic.tacticSeq| $tactic:tactic)` -> node tacticSeq #[node tacticSeq1Indented #[null #[tactic]]]
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), N_TACTIC_SEQ.get()) {
        return stx;
    }
    let a0 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(0));
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        a0.clone(),
        N_TACTIC_SEQ_INDENTED.get(),
    ) {
        return stx;
    }
    let null_arr = slean_init::core_data::init::prelude::syntax_get_arg(&a0, &Nat::small(0));
    let items = slean_init::core_data::init::prelude::syntax_get_args(&null_arr);
    if items.len() == 1 {
        items.iter().next().unwrap().clone()
    } else {
        stx
    }
}

pub fn fmt_conditional(m: &mut FmtM<'_>, initial_fmt: Obj, stx: Syntax) -> R<TaggedDoc> {
    // `ConditionalComponents` layout (6 obj fields):
    // 0: ifTk: Syntax, 1: cond: TaggedDoc, 2: thenTk: Syntax, 3: thenBody: Syntax,
    // 4: elseIfs: Array ConditionalElseIf, 5: elseTk?: Option Syntax, 6: elseBody?: Option Syntax
    // (check field count at runtime from ctor!)
    let opt_obj = run_fmt_m_closure(m, &initial_fmt, stx.clone())?;
    let Some(first_c) = LOption::<Obj>::from_obj(opt_obj).get().cloned() else {
        return Err(partial_formatter());
    };
    let has_newline = match (syntax_pos_q(&stx), syntax_tail_pos_q(&stx)) {
        (Some(p), Some(tp)) => get_line_infos(m, p, tp).len() > 1,
        _ => false,
    };
    let allow_flattening = !has_newline;

    let fc = first_c.ctor().expect("ConditionalComponents");
    let if_tk_stx = Syntax::from_obj(fc.field(0).clone());
    let cond_doc = TaggedDoc::from_obj(fc.field(1).clone());
    let then_tk_stx = Syntax::from_obj(fc.field(2).clone());
    let then_body_stx = Syntax::from_obj(fc.field(3).clone());
    let mut else_ifs_raw: Vec<(Syntax, Syntax, TaggedDoc, Syntax, Syntax)> =
        LArray::<Obj>::cast_ref(fc.field(4))
            .iter()
            .map(|ei| {
                let ec = ei.ctor().expect("ConditionalElseIf");
                (
                    Syntax::from_obj(ec.field(0).clone()),
                    Syntax::from_obj(ec.field(1).clone()),
                    TaggedDoc::from_obj(ec.field(2).clone()),
                    Syntax::from_obj(ec.field(3).clone()),
                    Syntax::from_obj(ec.field(4).clone()),
                )
            })
            .collect();
    let mut else_tk_q = LOption::<Syntax>::cast_ref(fc.field(5)).get().cloned();
    let mut else_body_q = LOption::<Syntax>::cast_ref(fc.field(6)).get().cloned();

    let env = m.ctx().env().clone();
    while let (Some(etk), Some(ebody)) = (else_tk_q.clone(), else_body_q.clone()) {
        let ebody = unwrap_single_tactic_seq(ebody);
        let ekind = slean_init::core_data::init::prelude::syntax_get_kind(ebody.clone());
        let Some(f) = get_conditional_formatter_q(&env, &ekind) else {
            break;
        };
        let next_opt = run_fmt_m_closure(m, &f, ebody)?;
        let Some(next_c) = LOption::<Obj>::from_obj(next_opt).get().cloned() else {
            break;
        };
        let nc = next_c.ctor().expect("ConditionalComponents");
        else_ifs_raw.push((
            etk,
            Syntax::from_obj(nc.field(0).clone()),
            TaggedDoc::from_obj(nc.field(1).clone()),
            Syntax::from_obj(nc.field(2).clone()),
            Syntax::from_obj(nc.field(3).clone()),
        ));
        else_tk_q = LOption::<Syntax>::cast_ref(nc.field(5)).get().cloned();
        else_body_q = LOption::<Syntax>::cast_ref(nc.field(6)).get().cloned();
    }

    let if_tk = fmt(m, if_tk_stx)?;
    let then_tk = fmt(m, then_tk_stx)?;
    let then_body = fmt(m, then_body_stx)?;
    let mut else_ifs = Vec::with_capacity(else_ifs_raw.len());
    for (etk, itk, cd, ttk, bdy) in else_ifs_raw {
        else_ifs.push(ElseIf {
            else_tk: fmt(m, etk)?,
            if_tk: fmt(m, itk)?,
            cond: cd,
            then_tk: fmt(m, ttk)?,
            then_block: fmt(m, bdy)?,
        });
    }
    let else_tk = fmt_opt(m, else_tk_q)?;
    let else_body = fmt_opt(m, else_body_q)?;
    Ok(layouts::conditional(
        if_tk,
        cond_doc,
        then_tk,
        then_body,
        &else_ifs,
        else_tk,
        else_body,
        allow_flattening,
    ))
}

#[lean_obj::lean_export("Lean.Fmt.fmtConditional", boxed)]
pub fn fmt_conditional_export(
    initial_fmt: Obj,
    stx: Syntax,
    ctx: &FmtContext,
    st: FmtState,
) -> Obj {
    let mut m = FmtM::new(ctx, st);
    let r = fmt_conditional(&mut m, initial_fmt, stx);
    m.result(r)
}

pub fn fmt_binder_groups(
    m: &mut FmtM<'_>,
    bgs: &LArray<LArray<LArray<Syntax>>>,
) -> R<Vec<Vec<Vec<TaggedDoc>>>> {
    let mut out = Vec::with_capacity(bgs.len());
    for bg in bgs.iter() {
        let mut g = Vec::with_capacity(bg.len());
        for sbg in bg.iter() {
            let mut sg = Vec::with_capacity(sbg.len());
            for b in sbg.iter() {
                sg.push(fmt(m, b.clone())?);
            }
            g.push(sg);
        }
        out.push(g);
    }
    Ok(out)
}

pub fn fmt_with_binder_pred(m: &mut FmtM<'_>, lhs: Syntax, rhs: Syntax) -> R<TaggedDoc> {
    let l = fmt(m, lhs)?;
    let r = fmt(m, rhs)?;
    Ok(nested(layouts::horizontal_or_vertical(&[l, r], true)))
}

pub fn fmt_quantifier_head(m: &mut FmtM<'_>, head: &QuantifierHeadComponents) -> R<QuantifierHead> {
    let quantifier = fmt(m, head.quantifier().clone())?;
    let binder_groups = match head.binders().view() {
        QuantifierBindersView::Binders { group } => fmt_binder_groups(m, group)?,
        QuantifierBindersView::Pred { lhs, rhs } => {
            vec![vec![vec![fmt_with_binder_pred(
                m,
                lhs.clone(),
                rhs.raw().clone(),
            )?]]]
        }
    };
    let type_ascription_tk_q = fmt_opt(m, head.type_ascription_tk_q().get().cloned())?;
    let type_q = fmt_opt(m, head.type_q().get().cloned())?;
    let separation_tk = fmt(m, head.comma_tk().clone())?;
    Ok(QuantifierHead {
        quantifier,
        binder_groups,
        type_ascription_tk_q,
        type_q,
        separation_tk,
    })
}

pub fn fmt_quantifier(m: &mut FmtM<'_>, deconstruct: Obj, stx: Syntax) -> R<TaggedDoc> {
    let env = m.ctx().env().clone();
    let mut deconstruct_q = Some(deconstruct);
    let mut cur = stx;
    let mut heads = Vec::new();
    while let Some(d) = deconstruct_q {
        let res = Closure::from_obj(d).apply1(cur.clone().into_obj());
        let Some(comp) = LOption::<Obj>::from_obj(res).get().cloned() else {
            break;
        };
        let cc = comp.ctor().expect("QuantifierComponents");
        let qhc = QuantifierHeadComponents::from_obj(cc.field(0).clone());
        let body = Syntax::from_obj(cc.field(1).clone());
        heads.push(qhc);
        cur = body;
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(cur.clone());
        deconstruct_q = get_quantifier_formatter_q(&env, &kind);
    }
    if heads.is_empty() {
        return Err(partial_formatter());
    }
    let mut q_heads = Vec::with_capacity(heads.len());
    for h in &heads {
        q_heads.push(fmt_quantifier_head(m, h)?);
    }
    let body = fmt(m, cur)?;
    Ok(layouts::quantified(&q_heads, body))
}

#[lean_obj::lean_export("Lean.Fmt.fmtQuantifier", boxed)]
pub fn fmt_quantifier_export(deconstruct: Obj, stx: Syntax, ctx: &FmtContext, st: FmtState) -> Obj {
    let mut m = FmtM::new(ctx, st);
    let r = fmt_quantifier(&mut m, deconstruct, stx);
    m.result(r)
}

// ---- fmtRawAsInSource, fmtRaw, fmtChoiceNode, fmtWith, fmt ----

pub fn fmt_raw_as_in_source(m: &mut FmtM<'_>, is_fallback: bool, stx: Syntax) -> R<TaggedDoc> {
    let (Some(pos), Some(tail_pos)) = (syntax_pos_q(&stx), syntax_tail_pos_q(&stx)) else {
        return Ok(text(m, "", &stx));
    };
    let src = m.ctx().text().source().as_str();
    if pos > tail_pos
        || tail_pos > src.len()
        || !src.is_char_boundary(pos)
        || !src.is_char_boundary(tail_pos)
    {
        return Err(malformed_input_syntax(stx, "invalid syntax position"));
    }
    let slice = &src[pos..tail_pos];
    let lines: Vec<FmtDoc> = slice
        .split('\n')
        .map(|s| cb::doc_text(LString::new(s)))
        .collect();
    let raw_doc = cb::doc_unindented(false, cb::doc_join_using(&cb::doc_hard_nl(), &lines));
    let mut d = tagged_node(m, raw_doc, &stx);
    if is_fallback {
        d = mk_raw_fallback(d);
    }
    Ok(d)
}

struct FmtRawCtx {
    anchor_col: usize,
    first_tok_pos: usize,
    last_tok_tail_pos: usize,
}

fn fmt_raw_token(m: &mut FmtM<'_>, rc: &FmtRawCtx, stx: &Syntax, tok: &str) -> R<TaggedDoc> {
    let leading = fmt_leading_whitespace(m, stx, |_m, _tk, sub| {
        let stop = pos_usize(sub.stop_pos());
        if stop <= rc.first_tok_pos {
            return Ok(Vec::new());
        }
        let s = substring_bounds(sub)
            .map(|(src, a, b)| &src[a..b])
            .unwrap_or("");
        let lines: Vec<FmtDoc> = s
            .split('\n')
            .map(|l| cb::doc_text(LString::new(&deindent(l, rc.anchor_col))))
            .collect();
        let range = Range::mk(sub.start_pos().clone(), sub.stop_pos().clone());
        Ok(vec![(
            untagged(cb::doc_join_using(&cb::doc_hard_nl(), &lines)),
            Some(range),
        )])
    })?;
    let trailing = fmt_trailing_whitespace(m, stx, |_m, _tk, sub| {
        let start = pos_usize(sub.start_pos());
        if start >= rc.last_tok_tail_pos {
            return Ok(Vec::new());
        }
        let s = substring_bounds(sub)
            .map(|(src, a, b)| &src[a..b])
            .unwrap_or("");
        let lines: Vec<FmtDoc> = s
            .split('\n')
            .enumerate()
            .map(|(i, l)| {
                let txt = if i == 0 {
                    l.to_string()
                } else {
                    deindent(l, rc.anchor_col)
                };
                cb::doc_text(LString::new(&txt))
            })
            .collect();
        let range = Range::mk(sub.start_pos().clone(), sub.stop_pos().clone());
        Ok(vec![(
            untagged(cb::doc_join_using(&cb::doc_hard_nl(), &lines)),
            Some(range),
        )])
    })?;
    let doc = tagged_text(m, token_doc(tok), stx);
    Ok(p::append(p::append(leading, doc), trailing))
}

fn fmt_raw_go(m: &mut FmtM<'_>, rc: &FmtRawCtx, stx: &Syntax, is_root: bool) -> R<TaggedDoc> {
    match stx.view() {
        SyntaxView::Missing => Ok(failure()),
        SyntaxView::Atom { val, .. } => fmt_raw_token(m, rc, stx, val.as_str()),
        SyntaxView::Ident { raw_val, .. } => {
            let s = substring_bounds(raw_val)
                .map(|(src, a, b)| src[a..b].to_string())
                .unwrap_or_default();
            fmt_raw_token(m, rc, stx, &s)
        }
        SyntaxView::Node { kind, args, .. } => {
            if kind == N_CHOICE.get() {
                if let Some(first) = args.iter().next() {
                    return fmt_raw_go(m, rc, first, is_root);
                }
            }
            let mut parts = Vec::with_capacity(args.len());
            for a in args.iter() {
                parts.push(fmt_raw_go(m, rc, a, false)?);
            }
            let doc = join(&parts);
            if is_root {
                Ok(doc)
            } else {
                let meta = doc.meta_data().clone();
                Ok(tagged_raw(m, doc.doc().clone(), stx).with_meta_data(meta))
            }
        }
    }
}

pub fn fmt_raw(m: &mut FmtM<'_>, is_fallback: bool, stx: Syntax) -> R<TaggedDoc> {
    let (Some(pos), Some(tail_pos)) = (syntax_pos_q(&stx), syntax_tail_pos_q(&stx)) else {
        return Ok(text(m, "", &stx));
    };
    let line_infos = get_line_infos(m, pos, tail_pos);
    let first_li = &line_infos[0];
    let first_start = pos_usize(first_li.start_pos());
    let byte_off = pos.saturating_sub(first_start);
    let line0 = first_li.line().as_str();
    let start_col = if byte_off <= line0.len() && line0.is_char_boundary(byte_off) {
        line0[..byte_off].chars().count()
    } else {
        line0.chars().count()
    };
    let anchor_lis: Vec<&SyntaxLineInfo> = line_infos[1..]
        .iter()
        .filter(|li| {
            let ls = pos_usize(li.start_pos());
            let all_ge = li.token_ranges().iter().all(|tr| range_start(tr) >= ls);
            let len = li.length().to_u64().unwrap_or(0);
            let ind = li.indentation().to_u64().unwrap_or(0);
            all_ge && len > ind
        })
        .collect();
    let mut anchor_col = start_col;
    for li in &anchor_lis {
        anchor_col = anchor_col.min(li.indentation().to_u64().unwrap_or(0) as usize);
    }
    let rc = FmtRawCtx {
        anchor_col,
        first_tok_pos: pos,
        last_tok_tail_pos: tail_pos,
    };
    let mut raw_doc = fmt_raw_go(m, &rc, &stx, true)?;
    let first_ind = first_li.indentation().to_u64().unwrap_or(0) as usize;
    let is_sep = start_col <= first_ind;
    let all_ge_start = anchor_lis
        .iter()
        .all(|li| (li.indentation().to_u64().unwrap_or(0) as usize) >= start_col);
    let are_aligned = line_infos.len() > 1 && (is_sep || all_ge_start);
    if are_aligned {
        raw_doc = untagged(cb::doc_aligned(raw_doc.doc().clone()));
    } else {
        raw_doc = nested(raw_doc);
    }
    let meta = raw_doc.meta_data().clone();
    raw_doc = tagged_raw(m, raw_doc.doc().clone(), &stx).with_meta_data(meta);
    if line_infos.len() > 1 {
        raw_doc = mark_multi_line_raw(raw_doc);
    }
    if is_fallback {
        raw_doc = mk_raw_fallback(raw_doc);
    }
    Ok(raw_doc)
}

pub fn fmt_atomic(m: &mut FmtM<'_>, stx: Syntax) -> R<TaggedDoc> {
    fmt_raw(m, false, stx)
}

#[lean_obj::lean_export("Lean.Fmt.fmtAtomic", boxed)]
pub fn fmt_atomic_export(stx: Syntax, ctx: &FmtContext, st: FmtState) -> Obj {
    let mut m = FmtM::new(ctx, st);
    let r = fmt_atomic(&mut m, stx);
    m.result(r)
}

pub fn fmt_choice_node(m: &mut FmtM<'_>, choice_stx: Syntax) -> R<TaggedDoc> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(&choice_stx);
    if args.is_empty() {
        return Ok(text(m, "", &choice_stx));
    }
    let saved = m.state().clone();
    let mut reference: Option<(TaggedDoc, FmtState)> = None;
    let mut alike = true;
    let mut missing_fmts = saved.missing_formatters().clone();
    let mut partial_fmts = saved.partial_formatters().clone();
    for stx in args.iter() {
        m.set_state(saved.clone());
        let doc = fmt(m, stx.clone())?;
        let cur = m.state().clone();
        missing_fmts = cur
            .missing_formatters()
            .fold(missing_fmts, |acc, k, v| acc.insert(k.clone(), v.clone()));
        partial_fmts = cur
            .partial_formatters()
            .fold(partial_fmts, |acc, k, v| acc.insert(k.clone(), v.clone()));
        if is_raw_fallback(&doc) {
            alike = false;
        } else if let Some((ref ref_doc, _)) = reference {
            if !cb::doc_beq(doc.doc(), ref_doc.doc()) {
                alike = false;
            }
        } else {
            reference = Some((doc, cur));
        }
    }
    if alike {
        if let Some((ref_doc, ref_st)) = reference {
            m.set_state(ref_st);
            return Ok(ref_doc);
        }
    }
    m.set_state(
        saved
            .with_missing_formatters(missing_fmts)
            .with_partial_formatters(partial_fmts),
    );
    let doc = fmt_raw(m, true, choice_stx.clone())?;
    if let Some(range) = p::syntax_range(&choice_stx) {
        let alt_kinds: Vec<Name> = args
            .iter()
            .map(|a| slean_init::core_data::init::prelude::syntax_get_kind(a.clone()))
            .collect();
        let entry = MissingChoiceResolution::mk(LArray::from_vec(alt_kinds));
        m.modify_state(|s| {
            let mcr = s.missing_choice_resolutions().clone().insert(range, entry);
            s.with_missing_choice_resolutions(mcr)
        });
    }
    Ok(doc)
}

pub fn get_formatter_for_kind_q(m: &FmtM<'_>, kind: &Name) -> Option<(Name, Obj)> {
    let env = m.ctx().env().clone();
    let opts = m.ctx().opts().clone();
    let providers = get_fmt_providers(env.clone());
    for entry in providers.iter() {
        use lean_types::lean::fmt::fmt_m::attribute::FmtProviderEntryApi as _;
        let res = Closure::from_obj(entry.provider().clone()).apply(vec![
            env.clone().into_obj(),
            opts.clone().into_obj(),
            kind.clone().into_obj(),
        ]);
        if let Some(pair) = LOption::<Prod<Name, Obj>>::from_obj(res).get() {
            return Some((pair.fst().clone(), pair.snd().clone()));
        }
    }
    None
}

fn fmt_with_closure(m: &mut FmtM<'_>, f: &Obj, formatter_name: Name, stx: Syntax) -> R<TaggedDoc> {
    fmt_with(
        m,
        &|m, s| run_fmt_m_closure(m, f, s).map(TaggedDoc::from_obj),
        formatter_name,
        stx,
    )
}

pub fn fmt_with(
    m: &mut FmtM<'_>,
    f: &dyn Fn(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>,
    formatter_name: Name,
    stx: Syntax,
) -> R<TaggedDoc> {
    match f(m, stx.clone()) {
        Ok(td) => Ok(tag(m, td, &stx)),
        Err(e) => {
            use lean_types::lean::fmt::fmt_m::error::{ErrorView, InternalError};
            if matches!(
                e.view(),
                ErrorView::Internal {
                    err: InternalError::PartialFormatter
                }
            ) {
                let r = fmt_raw(m, true, stx.clone())?;
                if let Some(range) = p::syntax_range(&stx) {
                    let pf = PartialFormatter::mk(stx, formatter_name);
                    m.modify_state(|s| {
                        let pfs = s.partial_formatters().clone().insert(range, pf);
                        s.with_partial_formatters(pfs)
                    });
                }
                Ok(r)
            } else {
                Err(e)
            }
        }
    }
}

/// Core `Lean.Fmt.fmt`: format any `Syntax` node in `FmtM`.
pub fn fmt(m: &mut FmtM<'_>, stx: Syntax) -> R<TaggedDoc> {
    match stx.view() {
        SyntaxView::Missing => Ok(failure()),
        SyntaxView::Atom { val, .. } => Ok(tagged_text(m, token_doc(val.as_str()), &stx)),
        SyntaxView::Ident { raw_val, .. } => {
            let s = substring_bounds(raw_val)
                .map(|(src, a, b)| src[a..b].to_string())
                .unwrap_or_default();
            Ok(tagged_text(m, token_doc(&s), &stx))
        }
        SyntaxView::Node { .. } => {
            let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
            let Some((f_name, f)) = get_formatter_for_kind_q(m, &kind) else {
                let doc = fmt_raw(m, true, stx.clone())?;
                if let Some(range) = p::syntax_range(&stx) {
                    let mf = MissingFormatter::mk(kind);
                    m.modify_state(|s| {
                        let mfs = s.missing_formatters().clone().insert(range, mf);
                        s.with_missing_formatters(mfs)
                    });
                }
                return Ok(doc);
            };
            fmt_with_closure(m, &f, f_name, stx)
        }
    }
}

#[lean_obj::lean_export("Lean.Fmt.fmt", boxed)]
pub fn fmt_export(stx: Syntax, ctx: &FmtContext, st: FmtState) -> Obj {
    let mut m = FmtM::new(ctx, st);
    let r = fmt(&mut m, stx);
    m.result(r)
}

// ---- Convenience formatting wrappers (Lean-exact signatures) ----

/// `Lean.Fmt.fmt?` (`Option Syntax → FmtM TaggedDoc`, returning `empty` on `None`).
pub fn fmt_opt(m: &mut FmtM<'_>, stx: Option<Syntax>) -> R<TaggedDoc> {
    match stx {
        None => Ok(empty()),
        Some(s) => fmt(m, s),
    }
}

/// Alias for [`fmt_opt`] (`fmt?` in Lean).
pub fn fmt_q(m: &mut FmtM<'_>, stx: Option<Syntax>) -> R<TaggedDoc> {
    fmt_opt(m, stx)
}

pub fn fmt_with_opt(
    m: &mut FmtM<'_>,
    f: &dyn Fn(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>,
    formatter_name: Name,
    stx: Option<Syntax>,
) -> R<TaggedDoc> {
    match stx {
        None => Ok(empty()),
        Some(s) => fmt_with(m, f, formatter_name, s),
    }
}

/// Alias for [`fmt_with_opt`] (`fmtWith?` in Lean).
pub fn fmt_with_q(
    m: &mut FmtM<'_>,
    f: &dyn Fn(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>,
    formatter_name: Name,
    stx: Option<Syntax>,
) -> R<TaggedDoc> {
    fmt_with_opt(m, f, formatter_name, stx)
}

pub fn fmt_array(m: &mut FmtM<'_>, stxs: &[Syntax]) -> R<Vec<TaggedDoc>> {
    let mut out = Vec::with_capacity(stxs.len());
    for s in stxs {
        out.push(fmt(m, s.clone())?);
    }
    Ok(out)
}

pub fn fmt_array_with(
    m: &mut FmtM<'_>,
    f: &dyn Fn(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>,
    formatter_name: Name,
    stxs: &[Syntax],
) -> R<Vec<TaggedDoc>> {
    let mut out = Vec::with_capacity(stxs.len());
    for s in stxs {
        out.push(fmt_with(m, f, formatter_name.clone(), s.clone())?);
    }
    Ok(out)
}

pub fn fmt_sep_array(m: &mut FmtM<'_>, elems_and_seps: &[Syntax]) -> R<SepArray> {
    Ok(SepArray::new(fmt_array(m, elems_and_seps)?))
}

pub fn fmt_sep_array_with(
    m: &mut FmtM<'_>,
    f: &dyn Fn(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>,
    formatter_name: Name,
    elems_and_seps: &[Syntax],
) -> R<SepArray> {
    let mut out = Vec::with_capacity(elems_and_seps.len());
    for (i, s) in elems_and_seps.iter().enumerate() {
        if i % 2 == 0 {
            out.push(fmt_with(m, f, formatter_name.clone(), s.clone())?);
        } else {
            out.push(fmt(m, s.clone())?);
        }
    }
    Ok(SepArray::new(out))
}

pub fn fmt_tsep_array(m: &mut FmtM<'_>, elems_and_seps: &[Syntax]) -> R<SepArray> {
    fmt_sep_array(m, elems_and_seps)
}

pub fn fmt_tsep_array_with(
    m: &mut FmtM<'_>,
    f: &dyn Fn(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>,
    formatter_name: Name,
    elems_and_seps: &[Syntax],
) -> R<SepArray> {
    fmt_sep_array_with(m, f, formatter_name, elems_and_seps)
}

// ---- Retained newlines & comments ----

pub fn fmt_leading_with_retained_newlines(
    m: &mut FmtM<'_>,
    stx: &Syntax,
    min_newlines: usize,
    max_newlines: usize,
) -> R<TaggedDoc> {
    fmt_leading_whitespace(m, stx, |_m, tk, sub| {
        let Some((src, a, b)) = substring_bounds(sub) else {
            return Err(malformed_input_syntax(
                tk.clone(),
                "substring is invalid and cannot be converted to a slice",
            ));
        };
        let n = src[a..b].bytes().filter(|&c| c == b'\n').count();
        let n = n.max(min_newlines).min(max_newlines);
        let nls: Vec<TaggedDoc> = (0..n).map(|_| hard_nl()).collect();
        Ok(vec![(join(&nls), None)])
    })
}

pub fn fmt_trailing_with_retained_newlines(
    m: &mut FmtM<'_>,
    stx: &Syntax,
    min_newlines: usize,
    max_newlines: usize,
) -> R<TaggedDoc> {
    fmt_trailing_whitespace(m, stx, |_m, tk, sub| {
        let Some((src, a, b)) = substring_bounds(sub) else {
            return Err(malformed_input_syntax(
                tk.clone(),
                "substring is invalid and cannot be converted to a slice",
            ));
        };
        let n = src[a..b].bytes().filter(|&c| c == b'\n').count();
        let n = n.max(min_newlines).min(max_newlines);
        let nls: Vec<TaggedDoc> = (0..n).map(|_| hard_nl()).collect();
        Ok(vec![(join(&nls), None)])
    })
}

pub fn fmt_array_with_retained_intermediate_newlines(
    m: &mut FmtM<'_>,
    stxs: &[Syntax],
) -> R<TaggedDoc> {
    if stxs.len() == 1 {
        return fmt(m, stxs[0].clone());
    }
    let mut acc = Vec::with_capacity(stxs.len());
    for (i, s) in stxs.iter().enumerate() {
        let d = fmt(m, s.clone())?;
        let tr = if i + 1 < stxs.len() {
            fmt_trailing_with_retained_newlines(m, s, 1, 2)?
        } else {
            empty()
        };
        acc.push(p::append(d, tr));
    }
    Ok(join(&acc))
}

fn fmt_comments_with_retained_newlines(
    comments: &[Comment],
    src: &str,
    ws_a: usize,
    ws_b: usize,
    is_leading: bool,
) -> (Vec<(TaggedDoc, Option<Range>)>, bool) {
    let top_level: Vec<&Comment> = comments
        .iter()
        .filter(|c| !matches!(c.placement(), CommentPlacement::AfterToken))
        .collect();
    let mut nl_before: HashMap<usize, usize> = HashMap::new();
    let mut ci = 0usize;
    for (rel, _) in src[ws_a..ws_b].match_indices('\n') {
        let nl_pos = ws_a + rel;
        while ci < top_level.len()
            && range_stop(top_level[ci].original_whitespace_range()) <= nl_pos
        {
            ci += 1;
        }
        if ci < top_level.len() {
            let r = top_level[ci].original_whitespace_range();
            if range_start(r) <= nl_pos && nl_pos < range_stop(r) {
                continue;
            }
        }
        *nl_before.entry(ci).or_insert(0) += 1;
    }

    let mut out = Vec::new();
    let mut inserted_any = false;
    for (i, c) in comments.iter().enumerate() {
        let prev_block = i > 0 && matches!(comments[i - 1].kind(), CommentKind::BlockComment);
        let mut n = nl_before.get(&i).copied().unwrap_or(0);
        if prev_block {
            n = n.max(1);
        }
        let max_n = if i == 0 || prev_block { 2 } else { 1 };
        for _ in 0..n.min(max_n) {
            out.push((hard_nl(), None));
            inserted_any = true;
        }
        let alts: Vec<TaggedDoc> = comment_render(c)
            .into_iter()
            .map(|r| {
                let ls: Vec<FmtDoc> = r
                    .rendered
                    .split('\n')
                    .map(|l| cb::doc_text(LString::new(l)))
                    .collect();
                untagged(cb::doc_join_using(&cb::doc_hard_nl(), &ls))
            })
            .collect();
        let mut d = free(one_of(&alts));
        if matches!(c.kind(), CommentKind::LineComment) {
            d = p::append(d, hard_nl());
            inserted_any = true;
        }
        out.push((d, Some(c.original_whitespace_range().clone())));
    }
    let last_block = comments
        .last()
        .is_some_and(|c| matches!(c.kind(), CommentKind::BlockComment));
    let mut final_n = nl_before.get(&comments.len()).copied().unwrap_or(0);
    if last_block {
        final_n = final_n.max(1);
    }
    let max_n = if comments.is_empty() {
        if is_leading { 0 } else { 2 }
    } else if last_block {
        2
    } else {
        1
    };
    for _ in 0..final_n.min(max_n) {
        out.push((hard_nl(), None));
        inserted_any = true;
    }
    (out, inserted_any)
}

pub fn fmt_leading_with_retained_newlines_and_comments(
    m: &mut FmtM<'_>,
    stx: &Syntax,
) -> R<TaggedDoc> {
    fmt_leading_whitespace(m, stx, |m, tk, sub| {
        let Some(range) = p::syntax_range(tk) else {
            return Err(malformed_input_syntax(tk.clone(), "missing token range"));
        };
        let Some((src, a, b)) = substring_bounds(sub) else {
            return Err(malformed_input_syntax(
                tk.clone(),
                "substring is invalid and cannot be converted to a slice",
            ));
        };
        let lis: Vec<SyntaxLineInfo> = m.ctx().line_infos().iter().cloned().collect();
        let cs = comments::parse_comments_str(&lis, &range, CommentWhitespace::Leading, src, a, b);
        Ok(fmt_comments_with_retained_newlines(&cs, src, a, b, true).0)
    })
}

pub fn fmt_trailing_with_retained_newlines_and_comments(
    m: &mut FmtM<'_>,
    stx: &Syntax,
    atleast_one_newline: bool,
) -> R<TaggedDoc> {
    fmt_trailing_whitespace(m, stx, |m, tk, sub| {
        let Some(range) = p::syntax_range(tk) else {
            return Err(malformed_input_syntax(tk.clone(), "missing token range"));
        };
        let Some((src, a, b)) = substring_bounds(sub) else {
            return Err(malformed_input_syntax(
                tk.clone(),
                "substring is invalid and cannot be converted to a slice",
            ));
        };
        let lis: Vec<SyntaxLineInfo> = m.ctx().line_infos().iter().cloned().collect();
        let cs = comments::parse_comments_str(&lis, &range, CommentWhitespace::Trailing, src, a, b);
        let top: Vec<Comment> = cs
            .into_iter()
            .filter(|c| !matches!(c.placement(), CommentPlacement::AfterToken))
            .collect();
        let (mut docs, inserted) = fmt_comments_with_retained_newlines(&top, src, a, b, false);
        if !inserted && atleast_one_newline {
            docs.push((hard_nl(), None));
        }
        Ok(docs)
    })
}

pub fn fmt_array_with_retained_intermediate_newlines_and_comments_with(
    m: &mut FmtM<'_>,
    mut f: impl FnMut(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>,
    stxs: &[Syntax],
) -> R<TaggedDoc> {
    if stxs.len() == 1 {
        return f(m, stxs[0].clone());
    }
    let mut acc = Vec::with_capacity(stxs.len());
    for (i, s) in stxs.iter().enumerate() {
        let d = f(m, s.clone())?;
        let tr = if i + 1 < stxs.len() {
            fmt_trailing_with_retained_newlines_and_comments(m, s, true)?
        } else {
            empty()
        };
        acc.push(p::append(d, tr));
    }
    Ok(join(&acc))
}

pub fn fmt_array_with_retained_intermediate_newlines_and_comments(
    m: &mut FmtM<'_>,
    stxs: &[Syntax],
) -> R<TaggedDoc> {
    fmt_array_with_retained_intermediate_newlines_and_comments_with(m, fmt, stxs)
}

#[derive(Clone)]
pub enum TrailingGroup {
    Group(SepArray),
    Trailing(TaggedDoc),
}

pub fn fmt_tsep_array_trailing_groups(
    m: &mut FmtM<'_>,
    elems_and_seps: &[Syntax],
) -> R<Vec<TrailingGroup>> {
    let mut acc = Vec::new();
    let mut pending = Vec::new();
    for (i, s) in elems_and_seps.iter().enumerate() {
        pending.push(fmt(m, s.clone())?);
        let is_sep = i % 2 != 0;
        if i + 1 < elems_and_seps.len() && is_sep {
            let anchor = if matches!(s.view(), SyntaxView::Node { args, .. } if args.is_empty())
                && slean_init::core_data::init::prelude::syntax_is_of_kind(
                    s.clone(),
                    &name(&["null"]),
                ) {
                &elems_and_seps[i - 1]
            } else {
                s
            };
            let tr = fmt_trailing_with_retained_newlines_and_comments(m, anchor, false)?;
            if !p::is_always_empty(&tr) {
                acc.push(TrailingGroup::Group(SepArray::new(std::mem::take(
                    &mut pending,
                ))));
                acc.push(TrailingGroup::Trailing(tr));
            }
        }
    }
    if !pending.is_empty() {
        acc.push(TrailingGroup::Group(SepArray::new(pending)));
    }
    Ok(acc)
}

pub fn fmt_tsep_array_with_retained_intermediate_newlines_and_comments(
    m: &mut FmtM<'_>,
    sep: &str,
    elems_and_seps: &[Syntax],
) -> R<TaggedDoc> {
    let groups = fmt_tsep_array_trailing_groups(m, elems_and_seps)?;
    let fmt_opt = SepArrayFormat::FillUsingSpacedSep {
        after_elem: None,
        trailing_sep: TrailingSep::RetainTrailingSep,
    };
    let docs: Vec<TaggedDoc> = groups
        .into_iter()
        .map(|g| match g {
            TrailingGroup::Group(sa) => layouts::sep_array(sep, sa, &fmt_opt),
            TrailingGroup::Trailing(t) => t,
        })
        .collect();
    Ok(join(&docs))
}

// ---- Choice resolution & comment collector ----

pub fn resolve_choice_nodes(ctx: &FmtContext, stx: &Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            if kind == N_CHOICE.get() {
                if let Some(range) = p::syntax_range(stx) {
                    let res = Closure::from_obj(ctx.resolve_choice_node().clone())
                        .apply1(range.into_obj());
                    if let Some(resolution) = LOption::<Obj>::from_obj(res).get() {
                        // ChoiceResolution { stx, chosenAltIdx }
                        let rc = resolution.ctor().expect("ChoiceResolution");
                        let r_stx = Syntax::cast_ref(rc.field(0));
                        let chosen = Nat::cast_ref(rc.field(1))
                            .to_u64()
                            .unwrap_or(usize::MAX as u64)
                            as usize;
                        let r_nargs =
                            slean_init::core_data::init::prelude::syntax_get_args(r_stx).len();
                        if r_nargs == args.len() {
                            let v: Vec<Syntax> = args.iter().cloned().collect();
                            if let Some(alt) = v.get(chosen) {
                                return resolve_choice_nodes(ctx, alt);
                            }
                        }
                    }
                }
            }
            let mapped: Vec<Syntax> = args.iter().map(|a| resolve_choice_nodes(ctx, a)).collect();
            use lean_types::init::prelude::SyntaxApi as _;
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(mapped))
        }
        _ => stx.clone(),
    }
}

fn is_antiquot_kind(kind: &Name) -> bool {
    match kind.view() {
        NameView::Str { pre, str: s } => matches!(
            (pre.view(), s.as_str()),
            (
                _,
                "antiquot" | "antiquot_scope" | "antiquot_splice" | "antiquot_suffix_splice"
            ) | (NameView::Anonymous, "token_antiquot")
        ),
        _ => false,
    }
}

fn same_line(line_infos: &[SyntaxLineInfo], a: usize, b: usize) -> bool {
    let idx = |pos: usize| {
        bin_search_rightmost(line_infos, &pos, |l| pos_usize(l.start_pos()), |x, y| x < y)
            .map(|(i, _)| i)
    };
    idx(a) == idx(b)
}

fn infix_operator_comment_collector(ctx: &Obj, stx: &Syntax) -> LArray<Prod<Comment, Range>> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(stx);
    if args.len() != 3 {
        return LArray::new();
    }
    let v: Vec<Syntax> = args.iter().cloned().collect();
    let (lhs, op, rhs) = (&v[0], &v[1], &v[2]);
    if !matches!(op.view(), SyntaxView::Atom { .. }) {
        return LArray::new();
    }
    let cc = ctx.ctor().expect("CommentCollector.Context");
    let env = LeanEnvironment::cast_ref(cc.field(0));
    let opts = Options::cast_ref(cc.field(1));
    let lis: Vec<SyntaxLineInfo> = LArray::<SyntaxLineInfo>::cast_ref(cc.field(2))
        .iter()
        .cloned()
        .collect();
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if get_infix_operation_q(env, opts, &kind).is_none() {
        return LArray::new();
    }
    let comments = collector_trailing_comments(ctx, op);
    if comments.is_empty() {
        return LArray::new();
    }
    let lhs_tail_range = syntax_tail_token(lhs).and_then(|t| p::syntax_range(&t));
    let op_range = p::syntax_range(op);
    let rhs_pos = syntax_pos_q(rhs);
    let (Some(lhs_r), Some(op_r), Some(rhs_p)) = (lhs_tail_range, op_range, rhs_pos) else {
        return LArray::new();
    };
    let on_lhs = same_line(&lis, range_stop(&lhs_r), range_start(&op_r));
    let on_rhs = same_line(&lis, range_stop(&op_r), rhs_p);
    let mut out = Vec::new();
    for c in comments {
        let on_op = matches!(c.placement(), CommentPlacement::AfterToken);
        if on_op && on_rhs {
            continue;
        }
        if on_op && on_lhs {
            out.push(Prod::new(c, lhs_r.clone()));
        } else {
            out.push(Prod::new(
                c.with_placement(CommentPlacement::OnLineBeforeToken),
                op_r.clone(),
            ));
        }
    }
    LArray::from_vec(out)
}

// ---- builtin_initialize registrations (called from module_init.rs) ----

fn mk_fmt_closure(f: fn(&mut FmtM<'_>, Syntax) -> R<TaggedDoc>) -> Obj {
    Closure::from_fn(3, move |args| {
        let stx = Syntax::from_obj(args[0].clone());
        let ctx = FmtContext::cast_ref(&args[1]);
        let st = FmtState::from_obj(args[2].clone());
        let mut m = FmtM::new(ctx, st);
        let r = f(&mut m, stx);
        m.result(r)
    })
    .into_obj()
}

fn mk_fmt_closure_with(cap: Obj, f: fn(&mut FmtM<'_>, Obj, Syntax) -> R<TaggedDoc>) -> Obj {
    Closure::from_fn_with(vec![cap], 3, move |caps, args| {
        let stx = Syntax::from_obj(args[0].clone());
        let ctx = FmtContext::cast_ref(&args[1]);
        let st = FmtState::from_obj(args[2].clone());
        let mut m = FmtM::new(ctx, st);
        let r = f(&mut m, caps[0].clone(), stx);
        m.result(r)
    })
    .into_obj()
}

fn mk_provider(
    f: impl Fn(&LeanEnvironment, &Options, &Name) -> Option<(Name, Obj)> + Send + Sync + 'static,
) -> Obj {
    Closure::from_fn(3, move |args| {
        let env = LeanEnvironment::cast_ref(&args[0]);
        let opts = Options::cast_ref(&args[1]);
        let kind = Name::cast_ref(&args[2]);
        match f(env, opts, kind) {
            Some((n, fm)) => LOption::some(Prod::new(n, fm)).into_obj(),
            None => LOption::<Prod<Name, Obj>>::none().into_obj(),
        }
    })
    .into_obj()
}

/// Registers the 8 builtin `FmtProvider`s in `Lean.Fmt.FmtM.Basic`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Basic.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Basic.3446410055._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_builtin_fmt_providers() -> Result<Obj, IoError> {
    let choice_prov = mk_provider(|_, _, k| {
        if k == N_CHOICE.get() {
            Some((
                N_FMT_CHOICE_NODE.get().clone(),
                mk_fmt_closure(fmt_choice_node),
            ))
        } else {
            None
        }
    });
    add_builtin_fmt_provider(Nat::small(1100), choice_prov)?;

    let fmt_attr_prov = mk_provider(|env, opts, k| {
        let attr = lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute::<Obj>::from_obj(
            FMT_ATTRIBUTE.get().clone(),
        );
        let id = Closure::from_fn(1, |args| args[0].clone()).into_obj();
        keyed_fmt_provider(&attr, id, env.clone(), opts, k)
            .get()
            .map(|p| (p.fst().clone(), p.snd().clone()))
    });
    add_builtin_fmt_provider(Nat::small(1000), fmt_attr_prov)?;

    let antiquot_prov = mk_provider(|_, _, k| {
        if is_antiquot_kind(k) {
            Some((N_FMT_ATOMIC.get().clone(), mk_fmt_closure(fmt_atomic)))
        } else {
            None
        }
    });
    add_builtin_fmt_provider(Nat::small(900), antiquot_prov)?;

    let infix_attr_prov = mk_provider(|env, opts, k| {
        let attr = lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute::<Obj>::from_obj(
            INFIX_FMT_ATTRIBUTE.get().clone(),
        );
        let mk = Closure::from_fn(1, |args| {
            mk_fmt_closure_with(args[0].clone(), |m, op, stx| {
                fmt_infix_operator(m, InfixOperation::from_obj(op), stx)
            })
        })
        .into_obj();
        keyed_fmt_provider(&attr, mk, env.clone(), opts, k)
            .get()
            .map(|p| (p.fst().clone(), p.snd().clone()))
    });
    add_builtin_fmt_provider(Nat::small(800), infix_attr_prov)?;

    let cond_attr_prov = mk_provider(|env, opts, k| {
        let attr = lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute::<Obj>::from_obj(
            CONDITIONAL_FMT_ATTRIBUTE.get().clone(),
        );
        let mk = Closure::from_fn(1, |args| {
            mk_fmt_closure_with(args[0].clone(), fmt_conditional)
        })
        .into_obj();
        keyed_fmt_provider(&attr, mk, env.clone(), opts, k)
            .get()
            .map(|p| (p.fst().clone(), p.snd().clone()))
    });
    add_builtin_fmt_provider(Nat::small(800), cond_attr_prov)?;

    let quant_attr_prov = mk_provider(|env, opts, k| {
        let attr = lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute::<Obj>::from_obj(
            QUANTIFIER_FMT_ATTRIBUTE.get().clone(),
        );
        let mk = Closure::from_fn(1, |args| {
            mk_fmt_closure_with(args[0].clone(), fmt_quantifier)
        })
        .into_obj();
        keyed_fmt_provider(&attr, mk, env.clone(), opts, k)
            .get()
            .map(|p| (p.fst().clone(), p.snd().clone()))
    });
    add_builtin_fmt_provider(Nat::small(800), quant_attr_prov)?;

    let derived_op_prov = mk_provider(|env, opts, k| {
        if let Some(op) = get_infix_operation_of_parser_descr_q(env, opts, k) {
            Some((
                N_FMT_INFIX.get().clone(),
                mk_fmt_closure_with(op.into_obj(), |m, op, stx| {
                    fmt_infix_operator(m, InfixOperation::from_obj(op), stx)
                }),
            ))
        } else if has_prefix_formatter(env, opts, k) {
            Some((
                N_FMT_PREFIX.get().clone(),
                mk_fmt_closure(fmt_prefix_operator),
            ))
        } else if has_postfix_formatter(env, opts, k) {
            Some((
                N_FMT_POSTFIX.get().clone(),
                mk_fmt_closure(fmt_postfix_operator),
            ))
        } else {
            None
        }
    });
    add_builtin_fmt_provider(Nat::small(600), derived_op_prov)?;

    let derived_atomic_prov = mk_provider(|env, opts, k| {
        if has_atomic_formatter(env, opts, k) {
            Some((N_FMT_ATOMIC.get().clone(), mk_fmt_closure(fmt_atomic)))
        } else {
            None
        }
    });
    add_builtin_fmt_provider(Nat::small(400), derived_atomic_prov)?;
    Ok(Obj::boxed(0))
}

/// Registers `infixOperatorCommentCollector` in `Lean.Fmt.FmtM.Basic`.
#[lean_obj::lean_export(
    "_private.Lean.Fmt.FmtM.Basic.0.Lean.Fmt.initFn._@.Lean.Fmt.FmtM.Basic.1359926795._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_infix_comment_collector() -> Result<Obj, IoError> {
    let collector = Closure::from_fn(2, |args| {
        infix_operator_comment_collector(&args[0], Syntax::cast_ref(&args[1])).into_obj()
    })
    .into_obj();
    add_builtin_comment_collector(Nat::small(500), collector)?;
    Ok(Obj::boxed(0))
}

#[allow(dead_code)]
fn _keep() {
    let _ = (
        attribute::get_comment_collectors,
        parse_comments_sub,
        pos_raw,
        Except::<FmtError, TaggedDoc>::ok,
    );
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedQuantifierChain.default", module = "Lean.Fmt.FmtM.Basic")] pub c_l_lean_fmt_instinhabitedquantifierchain_default "Lean.Fmt.instInhabitedQuantifierChain.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedquantifierchain_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedquantifierchain_default_closed_0 "Lean.Fmt.instInhabitedQuantifierChain.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedquantifierchain_default_closed_1 "Lean.Fmt.instInhabitedQuantifierChain.default._closed_1" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_fmt_instinhabitedquantifierchain_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
}
