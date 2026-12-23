//! Port of the rest of Lean v4.36.0's `src/Lean/DocString/Parser.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): the list types' `all` and `Ord` instances, `metadataContents`, `withPercents`,
//! `documentKinds` and `documentInfo` (spec 002 FR16). The Verso parser itself is `doc.rs`.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use slean_rt::containers::phash_map::PersistentHashMapExt;

/// `Ordering`'s constructor indices: `lt`, `eq`, `gt`.
const LT: usize = 0;
const EQ: usize = 1;
const GT: usize = 2;

lean_obj::import! {
    /// `instOrdOrderedListType._lam_0` (`compare`), as the instance holds it.
    pap fn ord_ordered_pap() -> Closure = "l_Lean_Doc_Parser_instOrdOrderedListType___lam__0___boxed" / 2;
    /// `instOrdUnorderedListType._lam_0` (`compare`), as the instance holds it.
    pap fn ord_unordered_pap() -> Closure = "l_Lean_Doc_Parser_instOrdUnorderedListType___lam__0___boxed" / 2;
}

fn document_info_kinds_pap() -> Closure {
    {
        lean_obj::import! {
            /// `documentInfo._lam_0` (`collectKinds`).
            pap fn p() -> Closure = "l_Lean_Doc_Parser_documentInfo___lam__0" / 1;
        }
        p()
    }
}

fn document_info_tokens_pap() -> Closure {
    {
        lean_obj::import! {
            /// `documentInfo._lam_1` (`collectTokens`: `id`).
            pap fn p() -> Closure = "l_Lean_Doc_Parser_documentInfo___lam__1___boxed" / 1;
        }
        p()
    }
}

/// `instance : Ord OrderedListType`: the exported `compare` (a closure over native code, so the
/// value can be persisted).
#[lean_obj::lean_export(
    "Lean.Doc.Parser.instOrdOrderedListType",
    module = "Lean.DocString.Parser"
)]
pub fn inst_ord_ordered_list_type() -> Obj {
    ord_ordered_pap().into_obj()
}

/// `instance : Ord UnorderedListType`.
#[lean_obj::lean_export(
    "Lean.Doc.Parser.instOrdUnorderedListType",
    module = "Lean.DocString.Parser"
)]
pub fn inst_ord_unordered_list_type() -> Obj {
    ord_unordered_pap().into_obj()
}

/// `instOrdOrderedListType._lam_0`: `numDot < parenAfter`.
#[lean_obj::lean_export("Lean.Doc.Parser.instOrdOrderedListType._lam_0", boxed)]
pub fn ord_ordered_compare(a: u8, b: u8) -> u8 {
    (match (a as usize, b as usize) {
        (0, 0) => EQ,
        (0, _) => LT,
        (_, 0) => GT,
        _ => EQ,
    }) as u8
}

/// `instOrdUnorderedListType._lam_0`: `asterisk < dash < plus`.
#[lean_obj::lean_export("Lean.Doc.Parser.instOrdUnorderedListType._lam_0", boxed)]
pub fn ord_unordered_compare(a: u8, b: u8) -> u8 {
    (match (a as usize, b as usize) {
        (0, 0) => EQ,
        (0, _) => LT,
        (1, 0) => GT,
        (1, 1) => EQ,
        (1, _) => LT,
        (_, 2) => EQ,
        _ => GT,
    }) as u8
}

/// `metadataContents`: a metadata block's fields, those of a structure instance.
#[lean_obj::lean_export("Lean.Doc.Parser.metadataContents", module = "Lean.DocString.Parser")]
pub fn metadata_contents() -> Parser {
    crate::grammar::term_basic::term_struct_inst_fields(crate::grammar::extra::sep_by_indent(
        crate::lean_globals::lean::parser::term::basic::STRUCT_INST_FIELD
            .get()
            .clone(),
        LString::new(", "),
        super::basic::symbol(&LString::new(", ")),
        true,
    ))
}

/// `documentKinds`: the syntax kinds that the Verso parser produces.
#[lean_obj::lean_export("Lean.Doc.Parser.documentKinds", module = "Lean.DocString.Parser")]
pub fn document_kinds() -> List<Name> {
    let in_parser = |x| lean_types::names::append(lean_name!("Lean.Doc.Parser"), x);
    let kinds = [
        name!("document"),
        name!("versoText"),
        name!("versoRef"),
        name!("versoLinkUrl"),
        name!("versoLinkRefUrl"),
        name!("versoImageAlt"),
        name!("versoCode"),
        name!("versoCodeLine"),
        name!("versoCodeBlock"),
        name!("headerMarker"),
        name!("listMarker"),
        name!("emphDelimiter"),
        name!("boldDelimiter"),
        name!("codeDelimiter"),
        name!("codeBlockFence"),
        name!("directiveDelimiter"),
        name!("inlineMathMarker"),
        name!("displayMathMarker"),
        name!("ArgVal.str"),
        name!("ArgVal.ident"),
        name!("ArgVal.num"),
        name!("Arg.anon"),
        name!("Arg.named"),
        name!("Arg.named_no_paren"),
        name!("Arg.flag_on"),
        name!("Arg.flag_off"),
        name!("LinkTarget.url"),
        name!("LinkTarget.ref"),
        name!("Inline.text"),
        name!("Inline.emph"),
        name!("Inline.bold"),
        name!("Inline.code"),
        name!("Inline.inline_math"),
        name!("Inline.display_math"),
        name!("Inline.link"),
        name!("Inline.image"),
        name!("Inline.footnote"),
        name!("Inline.linebreak"),
        name!("Inline.role"),
        name!("ListItem.item"),
        name!("DescItem.item"),
        name!("Block.para"),
        name!("Block.ul"),
        name!("Block.ol"),
        name!("Block.dl"),
        name!("Block.blockquote"),
        name!("Block.codeblock"),
        name!("Block.directive"),
        name!("Block.header"),
        name!("Block.link_ref"),
        name!("Block.footnote_ref"),
        name!("Block.metadata_block"),
        name!("Block.command"),
    ];
    List::from_vec(kinds.map(in_parser).into())
}

/// `documentInfo`'s `collectKinds`: the document kinds added to `s`, each only when absent.
fn collect_document_kinds(s: PersistentHashMap<Name, Obj>) -> PersistentHashMap<Name, Obj> {
    {
        let kinds = crate::lean_globals::lean::doc_string::parser::DOCUMENT_KINDS
            .get()
            .clone();
        kinds.iter().fold(s, |s, k| {
            if s.contains(k) {
                s
            } else {
                crate::parser::safe::entries::syntax_node_kind_set_insert(s, k.clone())
            }
        })
    }
}

/// `documentInfo`: parser information for Verso markup, listing the kinds that `documentFn`
/// produces. Its functions are the exported lambdas (closures over native code, so the parsers
/// that embed it can be persisted).
#[lean_obj::lean_export("Lean.Doc.Parser.documentInfo", module = "Lean.DocString.Parser")]
pub fn document_info() -> ParserInfo {
    ParserInfo::mk(
        document_info_tokens_pap().into_obj(),
        document_info_kinds_pap().into_obj(),
        FirstTokens::unknown(),
    )
}

/// `documentInfo._lam_0`: `collectKinds`.
#[lean_obj::lean_export("Lean.Doc.Parser.documentInfo._lam_0")]
pub fn document_info_lam_0(s: Obj) -> Obj {
    collect_document_kinds(PersistentHashMap::<Name, Obj>::from_obj(s)).into_obj()
}

/// `documentInfo._lam_1`: `collectTokens` (`id`).
#[lean_obj::lean_export("Lean.Doc.Parser.documentInfo._lam_1", boxed)]
pub fn document_info_lam_1(s: &Obj) -> Obj {
    s.clone()
}
