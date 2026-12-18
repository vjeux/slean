//! Port of the rest of Lean v4.35.0's `src/Lean/DocString/Parser.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): the list types' `all` and `Ord` instances, `metadataContents` and `withPercents`
//! (spec 002 FR16). The Verso parser itself is `doc.rs`.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::doc_string::parser::{OrderedListType, UnorderedListType};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;

/// `OrderedListType.all`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.OrderedListType.all",
    module = "Lean.DocString.Parser"
)]
pub fn ordered_list_type_all() -> List<lean_types::Boxed<OrderedListType>> {
    List::from_vec(vec![
        lean_types::Boxed::new(OrderedListType::NumDot),
        lean_types::Boxed::new(OrderedListType::ParenAfter),
    ])
}

/// `UnorderedListType.all`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.UnorderedListType.all",
    module = "Lean.DocString.Parser"
)]
pub fn unordered_list_type_all() -> List<lean_types::Boxed<UnorderedListType>> {
    List::from_vec(vec![
        lean_types::Boxed::new(UnorderedListType::Asterisk),
        lean_types::Boxed::new(UnorderedListType::Dash),
        lean_types::Boxed::new(UnorderedListType::Plus),
    ])
}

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

/// `fun c => { c with tokens := c.tokens.insert "%%%" "%%%" }`.
static ADD_PERCENTS: LeanLazy<Obj> = LeanLazy::new(|| {
    Closure::from_fn_with(Vec::new(), 1, |_, mut args| {
        let core = ParserContextCore::from_obj(args.pop().expect("the parser context"));
        let tokens = lean_obj::retype(crate::data::data::trie::insert(
            lean_obj::retype(core.tokens().clone()),
            &LString::new("%%%"),
            lean_obj::Value::into_obj(LString::new("%%%")),
        ));
        core.with_tokens(tokens).into_obj()
    })
    .into_obj()
});

/// `withPercents p`: `p` with `%%%` a token.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withPercents")]
pub fn with_percents(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    crate::parser::safe::entries::adapt_uncacheable_context_fn(ADD_PERCENTS.get().clone(), p, c, s)
}
