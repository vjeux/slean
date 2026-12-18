//! Lean/Data/Markdown/Parser/Html.lean (Lean v4.37.0, Apache 2.0).
//!
//! Raw HTML: the tag grammar of CommonMark §6.6, which raw inline HTML and the start condition of
//! complete-tag HTML blocks share, and the kinds of HTML block of CommonMark §4.6 with their end
//! conditions.

use crate::data::data::markdown::inline_cursor::{Cur, Src};
use crate::data::data::markdown::lines::{char_at, pos_at, pos_offset, slice_bytes};
use lean_obj::{LString, Nat};
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::lean::data::markdown::inline_cursor::InlineCursor;
use lean_types::lean::data::markdown::parser::html::{HtmlBlockKind, HtmlCloser, HtmlScanMemo};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Prod};
use slean_init::core_data::init::data::char::basic::char_is_whitespace;

type LOption<T> = lean_types::Option<T>;

/// `isTagNameChar c`: ASCII letters, digits and hyphens continue a tag name.
fn tag_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '-'
}

/// `isAttributeNameStart c`: an ASCII letter, `_` or `:` begins an attribute name.
fn attribute_name_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || c == ':'
}

/// `isAttributeNameChar c`: ASCII letters, digits, `_`, `.`, `:` and `-` continue an attribute
/// name.
fn attribute_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '-')
}

/// `isUnquotedValueChar c`: whether `c` may be part of an unquoted attribute value.
fn unquoted_value_char(c: char) -> bool {
    !(char_is_whitespace(c) || matches!(c, '"' | '\'' | '=' | '<' | '>' | '`'))
}

/// `skipTagWhitespace cur`: the cursor past the whitespace CommonMark permits inside an HTML tag
/// (§6.6): spaces, tabs and up to one line ending.
fn skip_tag_whitespace(src: &Src, cur: Cur) -> Cur {
    let mut cur = cur;
    let mut saw_line_ending = false;
    loop {
        match cur.front_q(src) {
            Some(' ' | '\t') => cur = cur.drop1(src),
            _ => {
                let Some((_, after_ending)) = cur.parse_line_ending_q(src) else {
                    break;
                };
                if saw_line_ending {
                    break;
                }
                saw_line_ending = true;
                cur = after_ending;
            }
        }
    }
    cur
}

/// `startsWithChars cur pat`: the cursor past `pat` when `cur` begins with its characters.
fn starts_with_chars(src: &Src, cur: Cur, pat: &[char]) -> Option<Cur> {
    let mut cur = cur;
    for &c in pat {
        if cur.front_q(src) != Some(c) {
            return None;
        }
        cur = cur.drop1(src);
    }
    Some(cur)
}

/// `advancePast cur pat`: the cursor past the first occurrence of `pat`, or none.
fn advance_past(src: &Src, cur: Cur, pat: &[char]) -> Option<Cur> {
    let mut cur = cur;
    while !cur.is_empty() {
        if let Some(after) = starts_with_chars(src, cur, pat) {
            return Some(after);
        }
        cur = cur.drop1(src);
    }
    None
}

/// `HtmlCloser.chars closer`: the characters of the closer.
fn closer_chars(closer: HtmlCloser) -> &'static [char] {
    match closer {
        HtmlCloser::Comment => &['-', '-', '>'],
        HtmlCloser::ProcessingInstruction => &['?', '>'],
        HtmlCloser::Cdata => &[']', ']', '>'],
        HtmlCloser::Declaration => &['>'],
    }
}

/// An `HtmlScanMemo` as offsets: for each closer (by its index), the start of the first search
/// for it that reached the end of the input without finding it.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Memo {
    failed: [Option<usize>; 4],
}

impl Memo {
    /// The offsets of the Lean memo `m`.
    pub fn of(m: &HtmlScanMemo) -> Memo {
        let at = |p: &LOption<SlicePos>| p.get().map(pos_offset);
        Memo {
            failed: [
                at(m.comment_q()),
                at(m.processing_instruction_q()),
                at(m.cdata_q()),
                at(m.declaration_q()),
            ],
        }
    }

    /// The Lean memo of these offsets.
    pub fn to_lean(self) -> HtmlScanMemo {
        let at = |p: Option<usize>| LOption::from_option(p.map(pos_at));
        let [c, pi, cd, d] = self.failed;
        HtmlScanMemo::mk(at(c), at(pi), at(cd), at(d))
    }
}

/// `advancePastCloser cur closer`: the cursor past the first occurrence of `closer`, or none. A
/// failed search is recorded, so a later search for the same closer from its start or beyond
/// fails without reading the input.
fn advance_past_closer(src: &Src, cur: Cur, closer: HtmlCloser, memo: &mut Memo) -> Option<Cur> {
    let k = closer as usize;
    if memo.failed[k].is_some_and(|q| q <= cur.start) {
        return None;
    }
    let after = advance_past(src, cur, closer_chars(closer));
    if after.is_none() {
        memo.failed[k] = Some(cur.start);
    }
    after
}

/// `parseAttributeValue? cur`: the cursor past an unquoted, single-quoted or double-quoted
/// attribute value.
fn parse_attribute_value(src: &Src, cur: Cur) -> Option<Cur> {
    match cur.front_q(src)? {
        '"' => advance_past(src, cur.drop1(src), &['"']),
        '\'' => advance_past(src, cur.drop1(src), &['\'']),
        c if unquoted_value_char(c) => Some(cur.skip_while(src, unquoted_value_char)),
        _ => None,
    }
}

/// `parseOpenTag? cur`: the cursor after an HTML open tag whose `<` is just before `cur`, which
/// points at an ASCII letter: the tag name, attributes (each after whitespace), optional
/// whitespace, an optional `/`, and `>`.
pub fn parse_open_tag(src: &Src, cur: Cur) -> Option<Cur> {
    let mut cur = cur.drop1(src).skip_while(src, tag_name_char);
    loop {
        let after_ws = skip_tag_whitespace(src, cur);
        if after_ws.start != cur.start && after_ws.front_q(src).is_some_and(attribute_name_start) {
            let after_name = after_ws.drop1(src).skip_while(src, attribute_name_char);
            let before_eq = skip_tag_whitespace(src, after_name);
            if before_eq.front_q(src) == Some('=') {
                cur = parse_attribute_value(src, skip_tag_whitespace(src, before_eq.drop1(src)))?;
            } else {
                cur = after_name;
            }
        } else {
            let after_slash = if after_ws.front_q(src) == Some('/') {
                after_ws.drop1(src)
            } else {
                after_ws
            };
            if after_slash.front_q(src) != Some('>') {
                return None;
            }
            return Some(after_slash.drop1(src));
        }
    }
}

/// `parseClosingTag? cur`: the cursor after an HTML closing tag whose `</` is just before `cur`:
/// the tag name, optional whitespace, and `>`.
pub fn parse_closing_tag(src: &Src, cur: Cur) -> Option<Cur> {
    if !cur.front_q(src).is_some_and(|c| c.is_ascii_alphabetic()) {
        return None;
    }
    let after_name = skip_tag_whitespace(src, cur.drop1(src).skip_while(src, tag_name_char));
    if after_name.front_q(src) != Some('>') {
        return None;
    }
    Some(after_name.drop1(src))
}

/// `parseProcessingInstruction? cur`: a processing instruction after its `<?`, through the
/// first `?>`.
pub fn parse_processing_instruction(src: &Src, cur: Cur, memo: &mut Memo) -> Option<Cur> {
    advance_past_closer(src, cur, HtmlCloser::ProcessingInstruction, memo)
}

/// `parseMarkupDeclaration? cur`: a comment, a CDATA section or a declaration after its `<!`.
pub fn parse_markup_declaration(src: &Src, cur: Cur, memo: &mut Memo) -> Option<Cur> {
    if let Some(after_dashes) = starts_with_chars(src, cur, &['-', '-']) {
        // `<!-->` and `<!--->` are complete comments; any other comment runs to the first `-->`.
        if after_dashes.front_q(src) == Some('>') {
            return Some(after_dashes.drop1(src));
        }
        if let Some(after_arrow) = starts_with_chars(src, after_dashes, &['-', '>']) {
            return Some(after_arrow);
        }
        advance_past_closer(src, after_dashes, HtmlCloser::Comment, memo)
    } else if let Some(after_cdata) =
        starts_with_chars(src, cur, &['[', 'C', 'D', 'A', 'T', 'A', '['])
    {
        advance_past_closer(src, after_cdata, HtmlCloser::Cdata, memo)
    } else {
        if !cur.front_q(src).is_some_and(|c| c.is_ascii_alphabetic()) {
            return None;
        }
        advance_past_closer(src, cur.drop1(src), HtmlCloser::Declaration, memo)
    }
}

/// `matchAscii? input p needle ignoreCase`: the position after `needle` at `p` in `input`
/// (`end` is `input.endExclusive`). With `ignore_case`, ASCII letters of the text match
/// `needle`'s in either case (`needle` lowercase).
fn match_ascii(b: &[u8], end: usize, p: usize, needle: &str, ignore_case: bool) -> Option<usize> {
    let end = end.min(b.len());
    let mut p = p;
    for c in needle.chars() {
        if p >= end {
            return None;
        }
        let (d, next) = char_at(b, p);
        if (if ignore_case {
            d.to_ascii_lowercase()
        } else {
            d
        }) != c
        {
            return None;
        }
        p = next;
    }
    Some(p)
}

/// The bounds of the subslice `text`.
fn bounds(text: &Subslice) -> (usize, usize) {
    (
        pos_offset(text.start_inclusive()),
        pos_offset(text.end_exclusive()),
    )
}

/// `equalsAscii text needle ignoreCase`: whether `text` is `needle`.
fn equals_ascii_in(b: &[u8], text: &Subslice, needle: &str, ignore_case: bool) -> bool {
    let (start, end) = bounds(text);
    match_ascii(b, end, start, needle, ignore_case) == Some(end)
}

/// `containsAscii text needle ignoreCase`: whether `text` contains `needle`.
fn contains_ascii_in(b: &[u8], text: &Subslice, needle: &str, ignore_case: bool) -> bool {
    let (mut p, end) = bounds(text);
    let end = end.min(b.len());
    while p < end {
        if match_ascii(b, end, p, needle, ignore_case).is_some() {
            return true;
        }
        p = char_at(b, p).1;
    }
    false
}

/// The raw text elements, whose HTML blocks end at an end tag (CommonMark §4.6, condition 1).
const RAW_TEXT_TAG_NAMES: [&str; 4] = ["pre", "script", "style", "textarea"];

/// `blockTagNames`: the block-level HTML elements whose tags start an HTML block that ends before
/// a blank line (CommonMark §4.6, start condition 6).
const BLOCK_TAG_NAMES: [&str; 62] = [
    "address",
    "article",
    "aside",
    "base",
    "basefont",
    "blockquote",
    "body",
    "caption",
    "center",
    "col",
    "colgroup",
    "dd",
    "details",
    "dialog",
    "dir",
    "div",
    "dl",
    "dt",
    "fieldset",
    "figcaption",
    "figure",
    "footer",
    "form",
    "frame",
    "frameset",
    "h1",
    "h2",
    "h3",
    "h4",
    "h5",
    "h6",
    "head",
    "header",
    "hr",
    "html",
    "iframe",
    "legend",
    "li",
    "link",
    "main",
    "menu",
    "menuitem",
    "nav",
    "noframes",
    "ol",
    "optgroup",
    "option",
    "p",
    "param",
    "search",
    "section",
    "summary",
    "table",
    "tbody",
    "td",
    "tfoot",
    "th",
    "thead",
    "title",
    "tr",
    "track",
    "ul",
];

/// `parseCompleteTagLine? cur`: a complete HTML open or closing tag after its `<`, followed only
/// by spaces and tabs (CommonMark §4.6, start condition 7); the cursor at the end of the input.
pub fn parse_complete_tag_line(src: &Src, cur: Cur) -> Option<Cur> {
    let after_tag = if cur.front_q(src) == Some('/') {
        parse_closing_tag(src, cur.drop1(src))?
    } else {
        if !cur.front_q(src).is_some_and(|c| c.is_ascii_alphabetic()) {
            return None;
        }
        parse_open_tag(src, cur)?
    };
    let at_end = after_tag.skip_while(src, |c| c == ' ' || c == '\t');
    at_end.is_empty().then_some(at_end)
}

/// A Lean cursor's result as an `Option InlineCursor` of `cur`'s source.
fn lean_cursor_q(src: &Src, after: Option<Cur>, cur: &InlineCursor) -> LOption<InlineCursor> {
    LOption::from_option(after.map(|c| src.lean_cursor(c, cur.line())))
}

/// An `HtmlM` result: the optional cursor and the memo.
fn html_m_result(
    src: &Src,
    after: Option<Cur>,
    cur: &InlineCursor,
    memo: Memo,
) -> Prod<LOption<InlineCursor>, HtmlScanMemo> {
    Prod::new(lean_cursor_q(src, after, cur), memo.to_lean())
}

/// `isTagNameChar c`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.isTagNameChar",
    boxed
)]
fn is_tag_name_char(c: char) -> bool {
    tag_name_char(c)
}

/// `isAttributeNameStart c`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.isAttributeNameStart",
    boxed
)]
fn is_attribute_name_start(c: char) -> bool {
    attribute_name_start(c)
}

/// `isAttributeNameChar c`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.isAttributeNameChar",
    boxed
)]
fn is_attribute_name_char(c: char) -> bool {
    attribute_name_char(c)
}

/// `isUnquotedValueChar c`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.isUnquotedValueChar",
    boxed
)]
fn is_unquoted_value_char(c: char) -> bool {
    unquoted_value_char(c)
}

/// `skipTagWhitespace cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.skipTagWhitespace",
    boxed
)]
fn skip_tag_whitespace_export(s: &Slice, cur: InlineCursor) -> InlineCursor {
    let src = Src::new(s, cur.source());
    let after = skip_tag_whitespace(&src, Cur::of(&cur));
    src.lean_cursor(after, cur.line())
}

/// The characters of a Lean `List Char`.
fn list_chars(pat: &List<Boxed<u32>>) -> Vec<char> {
    pat.iter()
        .map(|c| char::from_u32(c.get()).unwrap_or('A'))
        .collect()
}

/// `startsWithChars cur pat`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.startsWithChars",
    boxed
)]
fn starts_with_chars_export(
    s: &Slice,
    cur: InlineCursor,
    pat: &List<Boxed<u32>>,
) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    let after = starts_with_chars(&src, Cur::of(&cur), &list_chars(pat));
    lean_cursor_q(&src, after, &cur)
}

/// `advancePast cur pat`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.advancePast",
    boxed
)]
fn advance_past_export(
    s: &Slice,
    cur: InlineCursor,
    pat: &List<Boxed<u32>>,
) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    let after = advance_past(&src, Cur::of(&cur), &list_chars(pat));
    lean_cursor_q(&src, after, &cur)
}

/// `HtmlCloser.chars closer`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.HtmlCloser.chars",
    boxed,
    repr(x0 = u8)
)]
fn html_closer_chars(closer: HtmlCloser) -> List<Boxed<u32>> {
    List::from_vec(
        closer_chars(closer)
            .iter()
            .map(|&c| Boxed::new(c as u32))
            .collect(),
    )
}

/// `memo.failedFrom? closer`: the start of the first failed search for `closer`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.HtmlScanMemo.failedFrom?",
    boxed,
    red_arg(x1 borrowed, x2),
    red_arg_boxed,
    repr(x2 = u8)
)]
fn html_scan_memo_failed_from_q(
    _s: &Slice,
    memo: &HtmlScanMemo,
    closer: HtmlCloser,
) -> LOption<SlicePos> {
    match closer {
        HtmlCloser::Comment => memo.comment_q().clone(),
        HtmlCloser::ProcessingInstruction => memo.processing_instruction_q().clone(),
        HtmlCloser::Cdata => memo.cdata_q().clone(),
        HtmlCloser::Declaration => memo.declaration_q().clone(),
    }
}

/// `memo.recordFailure closer start`: the memo with the failed search for `closer` from `start`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.HtmlScanMemo.recordFailure",
    boxed,
    red_arg(x1, x2, x3),
    red_arg_boxed,
    repr(x2 = u8)
)]
fn html_scan_memo_record_failure(
    _s: &Slice,
    memo: HtmlScanMemo,
    closer: HtmlCloser,
    start: SlicePos,
) -> HtmlScanMemo {
    let start = LOption::some(start);
    match closer {
        HtmlCloser::Comment => memo.with_comment_q(start),
        HtmlCloser::ProcessingInstruction => memo.with_processing_instruction_q(start),
        HtmlCloser::Cdata => memo.with_cdata_q(start),
        HtmlCloser::Declaration => memo.with_declaration_q(start),
    }
}

/// `HtmlM.ofOption x?`: `x?` as an `HtmlM` computation, the memo unchanged.
#[lean_obj::lean_export(
    "Lean.Markdown.HtmlM.ofOption",
    erased = [1],
    boxed,
    red_arg(x2, x3)
)]
pub fn html_m_of_option(
    _s: &Slice,
    x_q: lean_obj::Obj,
    memo: HtmlScanMemo,
) -> Prod<lean_obj::Obj, HtmlScanMemo> {
    Prod::new(x_q, memo)
}

/// `advancePastCloser cur closer`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.advancePastCloser",
    boxed,
    repr(x2 = u8)
)]
fn advance_past_closer_export(
    s: &Slice,
    cur: InlineCursor,
    closer: HtmlCloser,
    memo: HtmlScanMemo,
) -> Prod<LOption<InlineCursor>, HtmlScanMemo> {
    let src = Src::new(s, cur.source());
    let mut m = Memo::of(&memo);
    let after = advance_past_closer(&src, Cur::of(&cur), closer, &mut m);
    html_m_result(&src, after, &cur, m)
}

/// `parseAttributeValue? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.parseAttributeValue?",
    boxed
)]
fn parse_attribute_value_q(s: &Slice, cur: InlineCursor) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    let after = parse_attribute_value(&src, Cur::of(&cur));
    lean_cursor_q(&src, after, &cur)
}

/// `parseOpenTag? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseOpenTag?", boxed)]
pub fn parse_open_tag_q(s: &Slice, cur: InlineCursor) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    let after = parse_open_tag(&src, Cur::of(&cur));
    lean_cursor_q(&src, after, &cur)
}

/// `parseClosingTag? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseClosingTag?", boxed)]
pub fn parse_closing_tag_q(s: &Slice, cur: InlineCursor) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    let after = parse_closing_tag(&src, Cur::of(&cur));
    lean_cursor_q(&src, after, &cur)
}

/// `parseProcessingInstruction? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseProcessingInstruction?", boxed)]
pub fn parse_processing_instruction_q(
    s: &Slice,
    cur: InlineCursor,
    memo: HtmlScanMemo,
) -> Prod<LOption<InlineCursor>, HtmlScanMemo> {
    let src = Src::new(s, cur.source());
    let mut m = Memo::of(&memo);
    let after = parse_processing_instruction(&src, Cur::of(&cur), &mut m);
    html_m_result(&src, after, &cur, m)
}

/// `parseMarkupDeclaration? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseMarkupDeclaration?", boxed)]
pub fn parse_markup_declaration_q(
    s: &Slice,
    cur: InlineCursor,
    memo: HtmlScanMemo,
) -> Prod<LOption<InlineCursor>, HtmlScanMemo> {
    let src = Src::new(s, cur.source());
    let mut m = Memo::of(&memo);
    let after = parse_markup_declaration(&src, Cur::of(&cur), &mut m);
    html_m_result(&src, after, &cur, m)
}

/// `matchAscii? input p needle ignoreCase`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.matchAscii?",
    boxed
)]
fn match_ascii_q(
    s: &Slice,
    input: &Subslice,
    p: SlicePos,
    needle: &LString,
    ignore_case: bool,
) -> LOption<SlicePos> {
    let end = pos_offset(input.end_exclusive());
    let q = match_ascii(
        slice_bytes(s),
        end,
        pos_offset(&p),
        needle.as_str(),
        ignore_case,
    );
    LOption::from_option(q.map(pos_at))
}

/// `startsWithAscii text needle ignoreCase`: whether `text` begins with `needle`.
#[lean_obj::lean_export("Lean.Markdown.startsWithAscii", boxed)]
pub fn starts_with_ascii(s: &Slice, text: Subslice, needle: &LString, ignore_case: bool) -> bool {
    let (start, end) = bounds(&text);
    match_ascii(slice_bytes(s), end, start, needle.as_str(), ignore_case).is_some()
}

/// `equalsAscii text needle ignoreCase`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.equalsAscii",
    boxed
)]
fn equals_ascii(s: &Slice, text: Subslice, needle: &LString, ignore_case: bool) -> bool {
    equals_ascii_in(slice_bytes(s), &text, needle.as_str(), ignore_case)
}

/// `containsAscii text needle ignoreCase`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.containsAscii",
    boxed
)]
fn contains_ascii(s: &Slice, text: &Subslice, needle: &LString, ignore_case: bool) -> bool {
    contains_ascii_in(slice_bytes(s), text, needle.as_str(), ignore_case)
}

/// `isRawTextTagName name`: whether `name` is, case-insensitively, `pre`, `script`, `style` or
/// `textarea`.
#[lean_obj::lean_export("Lean.Markdown.isRawTextTagName", boxed)]
pub fn is_raw_text_tag_name(s: &Slice, name: Subslice) -> bool {
    let b = slice_bytes(s);
    RAW_TEXT_TAG_NAMES
        .iter()
        .any(|n| equals_ascii_in(b, &name, n, true))
}

/// `blockTagNames`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Html.0.Lean.Markdown.blockTagNames",
    module = "Lean.Data.Markdown.Parser.Html"
)]
fn block_tag_names() -> List<LString> {
    List::from_vec(BLOCK_TAG_NAMES.iter().map(|n| LString::new(n)).collect())
}

/// `isBlockTagName name`: whether `name` is, case-insensitively, one of `blockTagNames`.
#[lean_obj::lean_export("Lean.Markdown.isBlockTagName", boxed)]
pub fn is_block_tag_name(s: &Slice, name: Subslice) -> bool {
    let b = slice_bytes(s);
    BLOCK_TAG_NAMES
        .iter()
        .any(|n| equals_ascii_in(b, &name, n, true))
}

/// `parseCompleteTagLine? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseCompleteTagLine?", boxed)]
pub fn parse_complete_tag_line_q(s: &Slice, cur: InlineCursor) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    let after = parse_complete_tag_line(&src, Cur::of(&cur));
    lean_cursor_q(&src, after, &cur)
}

/// `kind.endsAtBlankLine`: whether a block of this kind ends before a blank line instead of at a
/// line that contains an end marker.
#[lean_obj::lean_export(
    "Lean.Markdown.HtmlBlockKind.endsAtBlankLine",
    boxed,
    repr(x0 = u8)
)]
pub fn html_block_kind_ends_at_blank_line(kind: HtmlBlockKind) -> bool {
    matches!(kind, HtmlBlockKind::BlockTag | HtmlBlockKind::CompleteTag)
}

/// `kind.interruptsParagraph`: whether the first line of a block of this kind may interrupt a
/// paragraph.
#[lean_obj::lean_export(
    "Lean.Markdown.HtmlBlockKind.interruptsParagraph",
    boxed,
    repr(x0 = u8)
)]
pub fn html_block_kind_interrupts_paragraph(kind: HtmlBlockKind) -> bool {
    !matches!(kind, HtmlBlockKind::CompleteTag)
}

/// `kind.endConditionMet line`: whether `line` contains the end marker of a block of this kind.
#[lean_obj::lean_export(
    "Lean.Markdown.HtmlBlockKind.endConditionMet",
    boxed,
    repr(x1 = u8)
)]
pub fn html_block_kind_end_condition_met(s: &Slice, kind: HtmlBlockKind, line: &Subslice) -> bool {
    let b = slice_bytes(s);
    match kind {
        HtmlBlockKind::RawText => ["</pre>", "</script>", "</style>", "</textarea>"]
            .iter()
            .any(|t| contains_ascii_in(b, line, t, true)),
        HtmlBlockKind::Comment => contains_ascii_in(b, line, "-->", false),
        HtmlBlockKind::ProcessingInstruction => contains_ascii_in(b, line, "?>", false),
        HtmlBlockKind::Declaration => contains_ascii_in(b, line, ">", false),
        HtmlBlockKind::Cdata => contains_ascii_in(b, line, "]]>", false),
        HtmlBlockKind::BlockTag | HtmlBlockKind::CompleteTag => false,
    }
}

/// `HtmlBlockKind.ctorIdx`: the index of the kind's constructor.
#[lean_obj::lean_export(
    "Lean.Markdown.HtmlBlockKind.ctorIdx._impl",
    boxed,
    repr(x0 = u8)
)]
pub fn html_block_kind_ctor_idx_impl(x: HtmlBlockKind) -> Nat {
    Nat::small(x as usize)
}

/// `HtmlCloser.ctorIdx`: the index of the closer's constructor.
#[lean_obj::lean_export(
    "Lean.Markdown.HtmlCloser.ctorIdx._impl",
    boxed,
    repr(x0 = u8)
)]
pub fn html_closer_ctor_idx_impl(x: HtmlCloser) -> Nat {
    Nat::small(x as usize)
}
