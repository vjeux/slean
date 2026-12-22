//! Port entries of `Lean.DocString.Parser` (`# pending` in ports.txt until their batch's landing gate),
//! with the signatures abi-verify checks against compiled Lean's IR. Part 1.

#![forbid(unsafe_code)]

use super::doc as d;
use super::types::pos_usize;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::parser::types::{ParserContext, ParserState};

fn cl(o: &Obj) -> Closure {
    Closure::from_obj(o.clone())
}

/// `skipFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.skipFn", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn skip_fn(c: &ParserContext, s: &ParserState) -> ParserState {
    d::skip_fn(c, s.clone())
}
/// `withTrailing`.
pub fn with_trailing(ws: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_trailing(&cl(&ws), &c, s)
}

// Part 2.

/// `nl`.
pub fn nl(c: &ParserContext, s: ParserState) -> ParserState {
    d::nl(c, s)
}
/// `lineEnd`.
pub fn line_end(c: &ParserContext, s: ParserState) -> ParserState {
    d::line_end(c, s)
}
/// `pushMissing`.
pub fn push_missing(c: &ParserContext, s: ParserState) -> ParserState {
    d::push_missing(c, s)
}
/// `strFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.strFn")]
pub fn str_fn(str: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::str_fn(&str, &c, s)
}

// Part 3.

/// `blockOpenerFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn")]
pub fn block_opener_fn(c: ParserContext, s: ParserState) -> ParserState {
    d::block_opener_fn(&c, s)
}
/// `skipBlock`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock")]
pub fn skip_block(c: ParserContext, s: ParserState) -> ParserState {
    d::skip_block(&c, s)
}
/// `skipBlock.nonEmptyLine`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock.nonEmptyLine")]
pub fn skip_block_non_empty_line(c: ParserContext, s: ParserState) -> ParserState {
    d::non_empty_line_entry(&c, s)
}

// Part 4.

// Part 5.

use lean_types::lean::doc_string::parser::InlineCtxt;

/// `codeFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.codeFn")]
pub fn code_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::code_fn(&ctxt, &c, s)
}
/// `linkFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.linkFn")]
pub fn link_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::link_fn(&ctxt, &c, s)
}
/// `roleFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.roleFn")]
pub fn role_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::role_fn(&ctxt, &c, s)
}

// Part 6.

use lean_types::lean::data::position::FileMap;
use lean_types::lean::doc_string::parser::BlockCtxt;

/// `BlockCtxt.forDocString`.
#[lean_obj::lean_export("Lean.Doc.Parser.BlockCtxt.forDocString", boxed)]
pub fn block_ctxt_for_doc_string(
    text: FileMap,
    open_pos: &PosRaw,
    start: PosRaw,
    end: PosRaw,
) -> BlockCtxt {
    d::block_ctxt_for_doc_string(
        &text,
        pos_usize(open_pos),
        pos_usize(&start),
        pos_usize(&end),
    )
}
<<<<<<< branch
/// `blockTrailingWs`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockTrailingWs",
    boxed
)]
pub fn block_trailing_ws(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    d::block_trailing_ws(ctxt, c, s)
}
/// `blockSepFallback`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockSepFallback",
    boxed
)]
pub fn block_sep_fallback(base: &Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::block_sep_fallback(usize_of(base), &c, s)
}
/// `minContentIndent?`.
#[lean_obj::lean_export("Lean.Doc.Parser.minContentIndent?")]
pub fn min_content_indent_q(text: FileMap, start: PosRaw, end: PosRaw) -> lean_types::Option<Nat> {
    lean_types::Option::from_option(
        d::min_content_indent(&text, pos_usize(&start), pos_usize(&end)).map(Nat::small),
    )
}
/// `docStringBaseColumn`.
#[lean_obj::lean_export("Lean.Doc.Parser.docStringBaseColumn", boxed)]
pub fn doc_string_base_column(text: FileMap, open_pos: &PosRaw, start: PosRaw, end: PosRaw) -> Nat {
    Nat::small(d::doc_string_base_column(
        &text,
        pos_usize(open_pos),
        pos_usize(&start),
        pos_usize(&end),
    ))
}
/// `atDocStart`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atDocStart", boxed)]
pub fn at_doc_start(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_doc_start(ctxt, &c, pos_usize(p))
}
/// `atBolAt`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBolAt", boxed)]
pub fn at_bol_at(ctxt: &BlockCtxt, c: ParserContext, p: PosRaw) -> bool {
    d::at_bol_at(ctxt, &c, pos_usize(&p))
}
/// `atBol`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBol", boxed)]
pub fn at_bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> bool {
    d::at_bol(ctxt, &c, &s)
}
/// `atBaseColumn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBaseColumn", boxed)]
pub fn at_base_column(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_base_column(ctxt, &c, pos_usize(p))
}
/// `bol`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.bol", boxed)]
pub fn bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::bol(ctxt, &c, s)
}
/// `bolThen`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.bolThen", boxed)]
pub fn bol_then(
    ctxt: &BlockCtxt,
    p: Obj,
    description: LString,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::bol_then(ctxt, &cl(&p), &description, &c, s)
}
||||||| base
/// `blockTrailingWs`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockTrailingWs",
    boxed
)]
pub fn block_trailing_ws(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    d::block_trailing_ws(ctxt, c, s)
}
/// `blockSepFallback`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockSepFallback",
    boxed
)]
pub fn block_sep_fallback(base: &Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::block_sep_fallback(usize_of(base), &c, s)
}
/// `minContentIndent`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.minContentIndent")]
pub fn min_content_indent(text: FileMap, start: PosRaw, end: PosRaw, init: Nat) -> Nat {
    Nat::small(d::min_content_indent(
        &text,
        pos_usize(&start),
        pos_usize(&end),
        usize_of(&init),
    ))
}
/// `atDocStart`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atDocStart", boxed)]
pub fn at_doc_start(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_doc_start(ctxt, &c, pos_usize(p))
}
/// `atBolAt`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBolAt", boxed)]
pub fn at_bol_at(ctxt: &BlockCtxt, c: ParserContext, p: PosRaw) -> bool {
    d::at_bol_at(ctxt, &c, pos_usize(&p))
}
/// `atBol`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBol", boxed)]
pub fn at_bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> bool {
    d::at_bol(ctxt, &c, &s)
}
/// `atBaseColumn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBaseColumn", boxed)]
pub fn at_base_column(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_base_column(ctxt, &c, pos_usize(p))
}
/// `bol`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.bol", boxed)]
pub fn bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::bol(ctxt, &c, s)
}
/// `bolThen`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.bolThen", boxed)]
pub fn bol_then(
    ctxt: &BlockCtxt,
    p: Obj,
    description: LString,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::bol_then(ctxt, &cl(&p), &description, &c, s)
}
=======
>>>>>>> main

// Part 7.

// Part 8.

macro_rules! block_entries {
    ($( $(#[$doc:meta])* $name:ident => $target:path; )*) => {
        $( $(#[$doc])* pub fn $name(ctxt: BlockCtxt, c: ParserContext, s: ParserState) -> ParserState { $target(&ctxt, &c, s) } )*
    };
}

block_entries! {
    /// `descItemFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.descItemFn")] desc_item_fn => d::desc_item_fn;
    /// `blockquoteFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockquoteFn")] blockquote_fn => d::blockquote_fn;
    /// `unorderedListFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.unorderedListFn")] unordered_list_fn => d::unordered_list_fn;
    /// `orderedListFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.orderedListFn")] ordered_list_fn => d::ordered_list_fn;
    /// `definitionListFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.definitionListFn")] definition_list_fn => d::definition_list_fn;
    /// `paraFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.paraFn")] para_fn => d::para_fn;
    /// `headerFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.headerFn")] header_fn => d::header_fn;
    /// `codeBlockFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.codeBlockFn")] code_block_fn => d::code_block_fn;
    /// `directiveFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.directiveFn")] directive_fn => d::directive_fn;
    /// `blockCommandFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockCommandFn")] block_command_fn => d::block_command_fn;
    /// `linkRefFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.linkRefFn")] link_ref_fn => d::link_ref_fn;
    /// `footnoteRefFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.footnoteRefFn")] footnote_ref_fn => d::footnote_ref_fn;
    /// `blockFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockFn")] block_fn => d::block_fn;
    /// `blocksFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blocksFn")] blocks_fn => d::blocks_fn;
    /// `blocks1Fn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blocks1Fn")] blocks1_fn => d::blocks1_fn;
    /// `documentFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.documentFn")] document_fn => d::document_fn;
    /// `metadataBlockFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.metadataBlockFn")] metadata_block_fn => d::metadata_block_fn;
    /// `earlyStopErrorFn`.
    #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.earlyStopErrorFn")] early_stop_error_fn => d::early_stop_error_fn;
}

// Part 9.

use lean_types::lean::parser::types::Parser;

/// `ifVersoFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoFn")]
pub fn if_verso_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_fn(&cl(&a), &cl(&b), &c, s)
}
/// `ifVerso`.
pub fn if_verso(a: Parser, b: Parser) -> Parser {
    d::if_verso(&a, &b)
}
/// `ifVersoModuleDocsFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoModuleDocsFn")]
pub fn if_verso_module_docs_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_module_docs_fn(&cl(&a), &cl(&b), &c, s)
}
/// `ifVersoModuleDocs`.
pub fn if_verso_module_docs(a: Parser, b: Parser) -> Parser {
    d::if_verso_module_docs(&a, &b)
}
/// `withoutVersoSyntax`.
#[lean_obj::lean_export("Lean.Doc.Parser.withoutVersoSyntax")]
pub fn without_verso_syntax(p: Parser) -> Parser {
    d::without_verso_syntax(&p)
}

/// `strFn._lam_1` (src/Lean/DocString/Parser.lean:594), the second function `strFn` passes to
/// `asTokenFn` (its closed pap): `fun _ s => s`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.strFn._lam_1", boxed)]
pub fn str_fn_lam_1(_c: &lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::import! {
        pap fn p_l_private_lean_docstring_parser_0_lean_doc_parser_strfn_lam_1_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_DocString_Parser_0__Lean_Doc_Parser_strFn___lam__1___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn._lam_1._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_blockopenerfn_lam_1_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_1._boxed_const_1" = { let x_1 = 62u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn._lam_3._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_blockopenerfn_lam_3_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_3._boxed_const_1" = { let x_1 = 96u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn._lam_4._closed_3._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_blockopenerfn_lam_4_closed_3_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_4._closed_3._boxed_const_1" = { let x_1 = 58u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.headerFn._lam_6._closed_1._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_headerfn_lam_6_closed_1_boxed_const_1 "Lean.Doc.Parser.headerFn._lam_6._closed_1._boxed_const_1" = { let x_1 = 35u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.instInhabitedInlineCtxt", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_instinhabitedinlinectxt "Lean.Doc.Parser.instInhabitedInlineCtxt" = { c_l_lean_doc_parser_instinhabitedinlinectxt_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.instInhabitedInlineCtxt.default", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_instinhabitedinlinectxt_default "Lean.Doc.Parser.instInhabitedInlineCtxt.default" = {
        let v187_x_1 = nat(0);
        let v187_x_2 = obj(p_l_private_lean_docstring_parser_0_lean_doc_parser_strfn_lam_1_boxed_0());
        let v187_x_3 = 0u8;
        let v187_x_4 = boxed(0);
        let v187_x_5 = 1u8;
        ctor(0, [v187_x_4.clone(), v187_x_4.clone(), v187_x_2.clone(), v187_x_1.clone()], 2).u8(0, v187_x_5).u8(1, v187_x_3).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.linkFn._lam_0._closed_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_linkfn_lam_0_closed_0_boxed_const_1 "Lean.Doc.Parser.linkFn._lam_0._closed_0._boxed_const_1" = { let x_1 = 94u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.roleFn._lam_1._closed_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_rolefn_lam_1_closed_0_boxed_const_1 "Lean.Doc.Parser.roleFn._lam_1._closed_0._boxed_const_1" = { let x_1 = 123u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockCommandFn.intro._lam_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_blockcommandfn_intro_lam_0_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockCommandFn.intro._lam_0._boxed_const_1" = {
        let x_1 = 125u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.emphLike._lam_3._closed_1._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_emphlike_lam_3_closed_1_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.emphLike._lam_3._closed_1._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._closed_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_rolefn_bracketed_closed_0_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._closed_0._boxed_const_1" = {
        let x_1 = 91u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._lam_2._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_rolefn_bracketed_lam_2_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._lam_2._boxed_const_1" = {
        let x_1 = 93u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock.nonEmptyLine._closed_2._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_skipblock_nonemptyline_closed_2_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock.nonEmptyLine._closed_2._boxed_const_1" = {
        let x_1 = 10u32;
        boxed(x_1 as usize)
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "doc_entries/derived.rs"]
pub mod derived;
