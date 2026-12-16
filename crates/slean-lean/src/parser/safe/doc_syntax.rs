//! Port of the literal helpers of Lean v4.36.0's `src/Lean/DocString/Syntax.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0) on lean-obj's safe API: reading Verso literals (`getVersoText` and its
//! siblings, unescaping) and escaping link URLs and image alt texts.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, Syntax, SyntaxView, TSyntax, TSyntaxApi};

/// `longestBacktickRun str`.
pub fn longest_backtick_run(s: &str) -> usize {
    let (mut best, mut run) = (0, 0);
    for c in s.chars() {
        if c == '`' {
            run += 1;
            if run > best {
                best = run;
            }
        } else {
            run = 0;
        }
    }
    best
}

/// `versoCodeBoundarySpaces str`: code that starts and ends with a space and is not all spaces.
pub fn verso_code_boundary_spaces(s: &str) -> bool {
    s.starts_with(' ') && s.ends_with(' ') && s.chars().any(|c| c != ' ')
}

/// `unescapeVerso str` (private): a backslash takes the next character literally; a trailing one
/// is dropped.
pub fn unescape_verso(s: &str) -> String {
    let mut out = String::new();
    let mut it = s.chars();
    while let Some(c) = it.next() {
        if c == '\\' {
            if let Some(n) = it.next() {
                out.push(n);
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// `escapeVersoDelimited delimiters value` (private).
pub fn escape_verso_delimited(delimiters: &[char], value: &str) -> String {
    let mut out = String::new();
    for c in value.chars() {
        if c == '\\' || delimiters.contains(&c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// `escapeVersoLinkUrl value`.
pub fn escape_verso_link_url(value: &str) -> String {
    escape_verso_delimited(&[')'], value)
}

/// `escapeVersoImageAlt value`.
pub fn escape_verso_image_alt(value: &str) -> String {
    escape_verso_delimited(&[']'], value)
}

/// `Syntax.isLit? kind stx`.
fn is_lit(kind: &Name, stx: &Syntax) -> Option<String> {
    match stx.view() {
        SyntaxView::Node { kind: k, args, .. } if *k == *kind && args.len() == 1 => {
            match args.iter().next().map(|a| a.view()) {
                Some(SyntaxView::Atom { val, .. }) => Some(val.as_str().to_owned()),
                _ => None,
            }
        }
        _ => None,
    }
}

fn str_lit_kind() -> Name {
    use lean_types::init::prelude::NameApi as _;
    Name::str(Name::anonymous(), LString::new("str"))
}

pub(crate) fn verso_text_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_TEXT_KIND.get().clone() } else { str_lit_kind() })
}
pub(crate) fn verso_code_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_CODE_KIND.get().clone() } else { str_lit_kind() })
}
pub(crate) fn verso_code_line_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_CODE_LINE_KIND.get().clone() } else { str_lit_kind() })
}
pub(crate) fn verso_code_block_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_CODE_BLOCK_KIND.get().clone() } else { str_lit_kind() })
}
pub(crate) fn verso_ref_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_REF_KIND.get().clone() } else { str_lit_kind() })
}
pub(crate) fn verso_link_url_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_LINK_URL_KIND.get().clone() } else { str_lit_kind() })
}
pub(crate) fn verso_link_ref_url_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_LINK_REF_URL_KIND.get().clone() } else { str_lit_kind() })
}
pub(crate) fn verso_image_alt_kind() -> Name {
    slean_version::if_else_ge_4_36!({ crate::lean_globals::lean::doc_string::syntax::VERSO_IMAGE_ALT_KIND.get().clone() } else { str_lit_kind() })
}

fn lit(kind: &Name, s: &TSyntax) -> String {
    is_lit(kind, s.raw()).unwrap_or_default()
}

/// `TSyntax.getVersoText`.
pub fn get_verso_text(s: &TSyntax) -> String {
    unescape_verso(&lit(&verso_text_kind(), s))
}
/// `TSyntax.getVersoTextSource`.
pub fn get_verso_text_source(s: &TSyntax) -> String {
    lit(&verso_text_kind(), s)
}
/// `TSyntax.getVersoRefName`.
pub fn get_verso_ref_name(s: &TSyntax) -> String {
    lit(&verso_ref_kind(), s)
}
/// `TSyntax.getVersoLinkUrl`.
pub fn get_verso_link_url(s: &TSyntax) -> String {
    unescape_verso(&lit(&verso_link_url_kind(), s))
}
/// `TSyntax.getVersoLinkRefUrl`.
pub fn get_verso_link_ref_url(s: &TSyntax) -> String {
    lit(&verso_link_ref_url_kind(), s)
}
/// `TSyntax.getVersoImageAlt`.
pub fn get_verso_image_alt(s: &TSyntax) -> String {
    unescape_verso(&lit(&verso_image_alt_kind(), s))
}
/// `TSyntax.getVersoCodeLine`.
pub fn get_verso_code_line(s: &TSyntax) -> String {
    lit(&verso_code_line_kind(), s)
}

/// `TSyntax.getVersoCodeLines` / `getVersoCodeBlockLines`: the lines under the node's first child.
pub fn code_lines(s: &TSyntax) -> LArray<Syntax> {
    let first = slean_init::core_data::init::prelude::syntax_get_arg(s.raw(), &Nat::small(0));
    slean_init::core_data::init::prelude::syntax_get_args(&first)
}

/// `TSyntax.getVersoCode` / `getVersoCodeBlock`: the lines concatenated.
pub fn get_verso_code(s: &TSyntax) -> String {
    code_lines(s)
        .iter()
        .map(|l| get_verso_code_line(&TSyntax::mk(l.clone())))
        .collect()
}

/// Port entries of `Lean.DocString.Syntax`, with abi-gen's signatures.
pub mod entries {
    use super::*;

    fn ls(s: String) -> LString {
        LString::new(&s)
    }

    /// `longestBacktickRun`.
    pub fn longest_backtick_run(s: &LString) -> Nat {
        Nat::small(super::longest_backtick_run(s.as_str()))
    }
    /// `versoCodeBoundarySpaces`.
    pub fn verso_code_boundary_spaces(s: LString) -> bool {
        super::verso_code_boundary_spaces(s.as_str())
    }
    /// `unescapeVerso` (private).
    pub fn unescape_verso(s: &LString) -> LString {
        ls(super::unescape_verso(s.as_str()))
    }
    /// `escapeVersoLinkUrl`.
    pub fn escape_verso_link_url(s: &LString) -> LString {
        ls(super::escape_verso_link_url(s.as_str()))
    }
    /// `escapeVersoImageAlt`.
    pub fn escape_verso_image_alt(s: &LString) -> LString {
        ls(super::escape_verso_image_alt(s.as_str()))
    }
    /// `TSyntax.getVersoText`.
    pub fn get_verso_text(s: &TSyntax) -> LString {
        ls(super::get_verso_text(s))
    }
    /// `TSyntax.getVersoTextSource`.
    pub fn get_verso_text_source(s: &TSyntax) -> LString {
        ls(super::get_verso_text_source(s))
    }
    /// `TSyntax.getVersoRefName`.
    pub fn get_verso_ref_name(s: &TSyntax) -> LString {
        ls(super::get_verso_ref_name(s))
    }
    /// `TSyntax.getVersoLinkUrl`.
    pub fn get_verso_link_url(s: &TSyntax) -> LString {
        ls(super::get_verso_link_url(s))
    }
    /// `TSyntax.getVersoLinkRefUrl`.
    pub fn get_verso_link_ref_url(s: &TSyntax) -> LString {
        ls(super::get_verso_link_ref_url(s))
    }
    /// `TSyntax.getVersoImageAlt`.
    pub fn get_verso_image_alt(s: &TSyntax) -> LString {
        ls(super::get_verso_image_alt(s))
    }
    /// `TSyntax.getVersoCodeLine`.
    pub fn get_verso_code_line(s: &TSyntax) -> LString {
        ls(super::get_verso_code_line(s))
    }
    /// `TSyntax.getVersoCode`.
    pub fn get_verso_code(s: &TSyntax) -> LString {
        ls(super::get_verso_code(s))
    }
    /// `TSyntax.getVersoCodeBlock`.
    pub fn get_verso_code_block(s: &TSyntax) -> LString {
        ls(super::get_verso_code(s))
    }
    /// `TSyntax.getVersoCodeLines`.
    pub fn get_verso_code_lines(s: &TSyntax) -> lean_obj::Obj {
        lean_obj::Value::into_obj(super::code_lines(s))
    }
    /// `TSyntax.getVersoCodeBlockLines`.
    pub fn get_verso_code_block_lines(s: &TSyntax) -> lean_obj::Obj {
        lean_obj::Value::into_obj(super::code_lines(s))
    }
    /// `VersoText.view`.
    pub fn verso_text_view(s: &TSyntax) -> LString {
        ls(super::get_verso_text(s))
    }
    /// `VersoCode.view`.
    pub fn verso_code_view(s: &TSyntax) -> LString {
        ls(super::get_verso_code(s))
    }
    /// `VersoCodeBlock.view`.
    pub fn verso_code_block_view(s: &TSyntax) -> LString {
        ls(super::get_verso_code(s))
    }
}

/// Port entries of the `view`s over DocString/Syntax.lean's token syntax
/// (src/Lean/DocString/Syntax.lean).
pub mod kind_entries {
    use super::*;

    /// `VersoRefName.view`: `getVersoRefName`.
    pub fn verso_ref_name_view(s: &TSyntax) -> LString {
        LString::new(&get_verso_ref_name(s))
    }
    /// `VersoLinkUrl.view`: `getVersoLinkUrl`.
    pub fn verso_link_url_view(s: &TSyntax) -> LString {
        LString::new(&get_verso_link_url(s))
    }
    /// `VersoLinkRefUrl.view`: `getVersoLinkRefUrl`.
    pub fn verso_link_ref_url_view(s: &TSyntax) -> LString {
        LString::new(&get_verso_link_ref_url(s))
    }
    /// `VersoImageAlt.view`: `getVersoImageAlt`.
    pub fn verso_image_alt_view(s: &TSyntax) -> LString {
        LString::new(&get_verso_image_alt(s))
    }
    /// `VersoCodeLine.view`: `getVersoCodeLine`.
    pub fn verso_code_line_view(s: &TSyntax) -> LString {
        LString::new(&get_verso_code_line(s))
    }
    /// `VersoDocument.view`: `getVersoBlocks`.
    pub fn verso_document_view(doc: &TSyntax) -> LArray<Syntax> {
        slean_version::if_else_ge_4_36!({
            crate::parser::safe::doc_constants::get_verso_blocks(doc)
        } else {
            lean_calls::init::prelude::get_args(doc.raw())
        })
    }
    /// `VersoDelimiter.view`: `getVersoDelimiter`.
    pub fn verso_delimiter_view(delim: &TSyntax) -> LString {
        let _ = delim;
        slean_version::if_else_ge_4_36!({
            crate::parser::safe::doc_constants::get_verso_delimiter(delim)
        } else {
            LString::new("")
        })
    }
}
