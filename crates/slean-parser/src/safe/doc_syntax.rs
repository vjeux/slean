//! Port of the literal helpers of Lean v4.36.0's `src/Lean/DocString/Syntax.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0) on lean-obj's safe API: reading Verso literals (`getVersoText` and its
//! siblings, unescaping) and escaping link URLs and image alt texts.

#![forbid(unsafe_code)]

use lean_calls::lean::doc_string::syntax as dsyn;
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

fn lit(kind: &Name, s: &TSyntax) -> String {
    is_lit(kind, s.raw()).unwrap_or_default()
}

/// `TSyntax.getVersoText`.
pub fn get_verso_text(s: &TSyntax) -> String {
    unescape_verso(&lit(dsyn::VERSO_TEXT_KIND.get(), s))
}
/// `TSyntax.getVersoTextSource`.
pub fn get_verso_text_source(s: &TSyntax) -> String {
    lit(dsyn::VERSO_TEXT_KIND.get(), s)
}
/// `TSyntax.getVersoRefName`.
pub fn get_verso_ref_name(s: &TSyntax) -> String {
    lit(dsyn::VERSO_REF_KIND.get(), s)
}
/// `TSyntax.getVersoLinkUrl`.
pub fn get_verso_link_url(s: &TSyntax) -> String {
    unescape_verso(&lit(dsyn::VERSO_LINK_URL_KIND.get(), s))
}
/// `TSyntax.getVersoLinkRefUrl`.
pub fn get_verso_link_ref_url(s: &TSyntax) -> String {
    lit(dsyn::VERSO_LINK_REF_URL_KIND.get(), s)
}
/// `TSyntax.getVersoImageAlt`.
pub fn get_verso_image_alt(s: &TSyntax) -> String {
    unescape_verso(&lit(dsyn::VERSO_IMAGE_ALT_KIND.get(), s))
}
/// `TSyntax.getVersoCodeLine`.
pub fn get_verso_code_line(s: &TSyntax) -> String {
    lit(dsyn::VERSO_CODE_LINE_KIND.get(), s)
}

/// `TSyntax.getVersoCodeLines` / `getVersoCodeBlockLines`: the lines under the node's first child.
pub fn code_lines(s: &TSyntax) -> LArray<Syntax> {
    let first = lean_calls::init::prelude::get_arg(s.raw(), &Nat::small(0));
    lean_calls::init::prelude::get_args(&first)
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

/// Port entries of DocString/Syntax.lean's token kinds, the `view`s over its token syntax and its
/// coercions (src/Lean/DocString/Syntax.lean).
pub mod kind_entries {
    use super::*;
    use lean_obj::Value as _;
    use lean_types::init::prelude::NameApi as _;

    /// `Lean.Doc.Parser.<last>` (the token kinds name their parsers).
    fn doc_parser_name(last: &str) -> Name {
        ["Lean", "Doc", "Parser", last]
            .iter()
            .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
    }
    /// `versoTextKind : SyntaxNodeKind := ``versoText`.
    pub fn verso_text_kind() -> Name {
        doc_parser_name("versoText")
    }
    /// `versoRefKind`.
    pub fn verso_ref_kind() -> Name {
        doc_parser_name("versoRef")
    }
    /// `versoLinkUrlKind`.
    pub fn verso_link_url_kind() -> Name {
        doc_parser_name("versoLinkUrl")
    }
    /// `versoLinkRefUrlKind`.
    pub fn verso_link_ref_url_kind() -> Name {
        doc_parser_name("versoLinkRefUrl")
    }
    /// `versoImageAltKind`.
    pub fn verso_image_alt_kind() -> Name {
        doc_parser_name("versoImageAlt")
    }
    /// `versoCodeKind`.
    pub fn verso_code_kind() -> Name {
        doc_parser_name("versoCode")
    }
    /// `versoCodeLineKind`.
    pub fn verso_code_line_kind() -> Name {
        doc_parser_name("versoCodeLine")
    }
    /// `versoCodeBlockKind`.
    pub fn verso_code_block_kind() -> Name {
        doc_parser_name("versoCodeBlock")
    }
    /// `parseFailureKind : SyntaxNodeKind := `Lean.Doc.Parser.parseFailure`.
    pub fn parse_failure_kind() -> Name {
        doc_parser_name("parseFailure")
    }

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
        crate::safe::doc_constants::get_verso_blocks(doc)
    }
    /// `VersoDelimiter.view`: `getVersoDelimiter`.
    pub fn verso_delimiter_view(delim: &TSyntax) -> LString {
        crate::safe::doc_constants::get_verso_delimiter(delim)
    }

    lean_obj::import! {
        pap fn coe_element_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4__lean___lam__0___boxed" / 1;
        pap fn get_verso_blocks_pap() -> lean_obj::closure::Closure = "l_Lean_TSyntax_getVersoBlocks___boxed" / 1;
    }

    /// The element-to-category coercions' `coe s := ⟨s⟩` (the first instance's `_lam_0`, which
    /// every one of them shares).
    pub fn coe_element_lam_0(s: &lean_obj::Obj) -> lean_obj::Obj {
        s.clone()
    }
    /// The element-to-category coercions (`instance : Coe (TSyntax ``Parser.Inline.text)
    /// (TSyntax ``Parser.inline) where coe s := ⟨s⟩` and the rest): the shared `_lam_0`'s closure.
    pub fn inst_coe_element() -> lean_obj::Obj {
        coe_element_lam_0_pap().into_obj()
    }
    /// `instance : Coe VersoDocument (TSyntaxArray ``Parser.block) where coe doc :=
    /// doc.getVersoBlocks`: `getVersoBlocks`'s closure.
    pub fn inst_coe_verso_document() -> lean_obj::Obj {
        get_verso_blocks_pap().into_obj()
    }
}
