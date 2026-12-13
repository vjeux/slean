//! The parser on lean-obj's safe API (SAFETY.md tier 3; spec 024): each file ports one Lean file and
//! replaces the unsafe port of the same module when its batch is switched on (spec 004 FR3).

#![forbid(unsafe_code)]

pub mod basic;
pub mod compat_entries;
pub mod constants;
pub mod doc;
slean_version::if_ge_4_36! {
    pub mod doc_constants;
}
pub mod doc_entries;
pub mod doc_extension;
pub mod doc_extension_repr;
pub mod doc_formatter;
pub mod doc_parser_rest;
slean_version::if_ge_4_36! {
    pub mod doc_printer;
    pub mod doc_quot;
}
pub mod doc_syntax;
pub mod entries;
pub mod entries2;
pub mod extension;
pub mod imports;
pub mod lams;
pub mod links;
pub mod markdown;
pub mod module;
pub mod str_interpolation;
pub mod tactic_doc;
pub mod term_comments;
pub mod term_doc;
pub mod term_preds;
pub mod types;
slean_version::if_ge_4_36! {
    pub mod view;
}
