//! Port entries of `Lean.DocString.Parser` (Lean v4.35.0's `src/Lean/DocString/Parser.lean`): its
//! public parser functions with the signatures abi-verify checks against compiled Lean's IR.

#![forbid(unsafe_code)]

use super::doc as d;
use super::types::pos_usize;
use lean_obj::closure::Closure;
use lean_obj::{Int, LString, Nat, Obj, Value};
use lean_types::init::prelude::{PosRaw, SourceInfo};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::doc_string::parser::{BlockCtxt, InlineCtxt};
use lean_types::lean::parser::types::{Parser, ParserContext, ParserState};
use lean_types::prelude::*;

fn cl(o: &Obj) -> Closure {
    Closure::from_obj(o.clone())
}

/// `Option Nat` as the column bound of `nameArgWhitespace`.
fn multiline_of(o: &lean_types::Option<Nat>) -> Option<usize> {
    o.get().map(|n| n.to_small().unwrap_or(usize::MAX))
}

/// `skipFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.skipFn", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn skip_fn(c: &ParserContext, s: &ParserState) -> ParserState {
    d::skip_fn(c, s.clone())
}

/// `ignoreFn p`.
#[lean_obj::lean_export("Lean.Doc.Parser.ignoreFn")]
pub fn ignore_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::ignore_fn(&cl(&p), &c, s)
}

/// `asStringFn p quoted transform`.
#[lean_obj::lean_export("Lean.Doc.Parser.asStringFn", boxed)]
pub fn as_string_fn(
    p: Obj,
    quoted: bool,
    transform: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let (p, transform) = (cl(&p), cl(&transform));
    d::as_string_fn_with(
        |c, s| super::types::run(&p, c, s),
        quoted,
        &|x| {
            LString::from_obj(transform.apply1(LString::new(&x).into_obj()))
                .as_str()
                .to_string()
        },
        &c,
        s,
    )
}

/// `fakeAtom str info`.
#[lean_obj::lean_export("Lean.Doc.Parser.fakeAtom", boxed, red_arg(x0, x1, x3))]
pub fn fake_atom(
    str: LString,
    info: SourceInfo,
    _c: &ParserContext,
    s: ParserState,
) -> ParserState {
    d::fake_atom(str.as_str(), info, s)
}

/// `recoverBlock p final`.
#[lean_obj::lean_export("Lean.Doc.Parser.recoverBlock")]
pub fn recover_block(p: Obj, fin: Obj, c: ParserContext, s: ParserState) -> ParserState {
    let (p, fin) = (cl(&p), cl(&fin));
    d::recover_block_then(
        move |c, s| super::types::run(&p, c, s),
        move |c, s| super::types::run(&fin, c, s),
        &c,
        s,
    )
}

/// `inlineTextChar`.
#[lean_obj::lean_export("Lean.Doc.Parser.inlineTextChar", boxed)]
pub fn inline_text_char(c: &ParserContext, s: ParserState) -> ParserState {
    d::inline_text_char(c, s)
}

macro_rules! plain_entries {
    ($( $(#[$doc:meta])* $name:ident => $target:path; )*) => {
        $( $(#[$doc])* pub fn $name(c: ParserContext, s: ParserState) -> ParserState { $target(&c, s) } )*
    };
}

plain_entries! {
    /// `blockOpener`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockOpener")] block_opener => d::block_opener;
    /// `val`.
    #[lean_obj::lean_export("Lean.Doc.Parser.val")] val => d::val;
    /// `arg`.
    #[lean_obj::lean_export("Lean.Doc.Parser.arg")] arg => d::arg;
    /// `code`.
    #[lean_obj::lean_export("Lean.Doc.Parser.code")] code => d::code;
    /// `math`.
    #[lean_obj::lean_export("Lean.Doc.Parser.math")] math => d::math;
    /// `text`.
    #[lean_obj::lean_export("Lean.Doc.Parser.text")] text => d::text;
    /// `image`.
    #[lean_obj::lean_export("Lean.Doc.Parser.image")] image => d::image;
}

/// `args multiline`.
#[lean_obj::lean_export("Lean.Doc.Parser.args")]
pub fn args(multiline: lean_types::Option<Nat>, c: ParserContext, s: ParserState) -> ParserState {
    d::args(multiline_of(&multiline), &c, s)
}

/// `nameAndArgs multiline`.
#[lean_obj::lean_export("Lean.Doc.Parser.nameAndArgs")]
pub fn name_and_args(
    multiline: lean_types::Option<Nat>,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::name_and_args(multiline_of(&multiline), &c, s)
}

macro_rules! inline_entries {
    ($( $(#[$doc:meta])* $name:ident => $target:path; )*) => {
        $( $(#[$doc])* pub fn $name(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState { $target(&ctxt, &c, s) } )*
    };
}

inline_entries! {
    /// `emph`.
    #[lean_obj::lean_export("Lean.Doc.Parser.emph")] emph => d::emph;
    /// `bold`.
    #[lean_obj::lean_export("Lean.Doc.Parser.bold")] bold => d::bold;
    /// `link`.
    #[lean_obj::lean_export("Lean.Doc.Parser.link")] link => d::link;
    /// `footnote`.
    #[lean_obj::lean_export("Lean.Doc.Parser.footnote")] footnote => d::footnote;
    /// `role`.
    #[lean_obj::lean_export("Lean.Doc.Parser.role")] role => d::role;
    /// `delimitedInline`.
    #[lean_obj::lean_export("Lean.Doc.Parser.delimitedInline")] delimited_inline => d::delimited_inline;
    /// `inline`.
    #[lean_obj::lean_export("Lean.Doc.Parser.inline")] inline => d::inline;
}

macro_rules! block_entries {
    ($( $(#[$doc:meta])* $name:ident => $target:path; )*) => {
        $( $(#[$doc])* pub fn $name(ctxt: BlockCtxt, c: ParserContext, s: ParserState) -> ParserState { $target(&ctxt, &c, s) } )*
    };
}

block_entries! {
    /// `metadataBlock`.
    #[lean_obj::lean_export("Lean.Doc.Parser.metadataBlock")] metadata_block => d::metadata_block;
    /// `listItem`.
    #[lean_obj::lean_export("Lean.Doc.Parser.listItem")] list_item => d::list_item;
    /// `descItem`.
    #[lean_obj::lean_export("Lean.Doc.Parser.descItem")] desc_item => d::desc_item;
    /// `blockquote`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockquote")] blockquote => d::blockquote;
    /// `unorderedList`.
    #[lean_obj::lean_export("Lean.Doc.Parser.unorderedList")] unordered_list => d::unordered_list;
    /// `orderedList`.
    #[lean_obj::lean_export("Lean.Doc.Parser.orderedList")] ordered_list => d::ordered_list;
    /// `definitionList`.
    #[lean_obj::lean_export("Lean.Doc.Parser.definitionList")] definition_list => d::definition_list;
    /// `para`.
    #[lean_obj::lean_export("Lean.Doc.Parser.para")] para => d::para;
    /// `header`.
    #[lean_obj::lean_export("Lean.Doc.Parser.header")] header => d::header;
    /// `codeBlock`.
    #[lean_obj::lean_export("Lean.Doc.Parser.codeBlock")] code_block => d::code_block;
    /// `directive`.
    #[lean_obj::lean_export("Lean.Doc.Parser.directive")] directive => d::directive;
    /// `block_command`.
    #[lean_obj::lean_export("Lean.Doc.Parser.block_command")] block_command => d::block_command;
    /// `linkRef`.
    #[lean_obj::lean_export("Lean.Doc.Parser.linkRef")] link_ref => d::link_ref;
    /// `footnoteRef`.
    #[lean_obj::lean_export("Lean.Doc.Parser.footnoteRef")] footnote_ref => d::footnote_ref;
    /// `block`.
    #[lean_obj::lean_export("Lean.Doc.Parser.block")] block => d::block_fn;
    /// `blocks`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blocks")] blocks => d::blocks;
    /// `blocks1`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blocks1")] blocks1 => d::blocks1;
    /// `document`.
    #[lean_obj::lean_export("Lean.Doc.Parser.document")] document => d::document_fn;
}

/// `lookaheadOrderedListIndicator ctxt p`: `p type n` applied as compiled code passes it.
#[lean_obj::lean_export("Lean.Doc.Parser.lookaheadOrderedListIndicator")]
pub fn lookahead_ordered_list_indicator(
    ctxt: BlockCtxt,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::lookahead_ordered_list_indicator(
        &ctxt,
        move |ty, n, c, s| {
            let f = cl(&p).apply2(Obj::boxed(ty as usize), Int::of_nat(&n).into_obj());
            super::types::run(&cl(&f), c, s)
        },
        &c,
        s,
    )
}

/// `lookaheadUnorderedListIndicator ctxt p`.
#[lean_obj::lean_export("Lean.Doc.Parser.lookaheadUnorderedListIndicator")]
pub fn lookahead_unordered_list_indicator(
    ctxt: BlockCtxt,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::lookahead_unordered_list_indicator(
        &ctxt,
        move |ty, c, s| {
            let f = cl(&p).apply1(Obj::boxed(ty as usize));
            super::types::run(&cl(&f), c, s)
        },
        &c,
        s,
    )
}

/// `BlockCtxt.forDocString text startPos endPos`.
#[lean_obj::lean_export("Lean.Doc.Parser.BlockCtxt.forDocString")]
pub fn block_ctxt_for_doc_string(text: FileMap, start: PosRaw, end: PosRaw) -> BlockCtxt {
    crate::env::raw_fields::read_the_file();
    d::block_ctxt_for_doc_string(&text, pos_usize(&start), pos_usize(&end))
}

/// `ifVersoFn ifVerso ifNotVerso`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoFn")]
pub fn if_verso_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_fn(&cl(&a), &cl(&b), &c, s)
}

/// `Lean.Doc.Parser.ifVerso ifVerso ifNotVerso`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVerso")]
pub fn if_verso(a: Parser, b: Parser) -> Parser {
    d::if_verso(&a, &b)
}

/// `ifVersoModuleDocsFn ifVerso ifNotVerso`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoModuleDocsFn")]
pub fn if_verso_module_docs_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_module_docs_fn(&cl(&a), &cl(&b), &c, s)
}

/// `Lean.Doc.Parser.ifVersoModuleDocs ifVerso ifNotVerso`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoModuleDocs")]
pub fn if_verso_module_docs(a: Parser, b: Parser) -> Parser {
    d::if_verso_module_docs(&a, &b)
}

/// `withoutVersoSyntax p`.
#[lean_obj::lean_export("Lean.Doc.Parser.withoutVersoSyntax")]
pub fn without_verso_syntax(p: Parser) -> Parser {
    d::without_verso_syntax(&p)
}

#[path = "doc_entries/derived.rs"]
pub mod derived;
