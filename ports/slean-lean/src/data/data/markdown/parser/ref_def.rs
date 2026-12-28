//! Lean/Data/Markdown/Parser/RefDef.lean (Lean v4.37.0, Apache 2.0).
//!
//! Link reference definitions (CommonMark §4.7), which the block parser extracts from the front of
//! paragraphs at a setext heading underline and once the block structure is complete.

use crate::data::data::markdown::inline_cursor::{Cur, Src};
use crate::data::data::markdown::inline_source::inline_source_of_lines;
use crate::data::data::markdown::lines::{line_ending_at, pos_at, pos_offset};
use crate::data::data::markdown::parser::link_syntax::{parse_link_destination, parse_link_title};
use crate::data::data::markdown::text::is_ascii_punctuation;
use lean_obj::LArray;
use lean_types::Prod;
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::lean::data::markdown::block::Raw;
use lean_types::lean::data::markdown::block::RawApi;
use lean_types::lean::data::markdown::inline::LinkDestinationApi;
use lean_types::lean::data::markdown::inline::RefDefApi;
use lean_types::lean::data::markdown::inline::{LinkTitle, RefDef};
use lean_types::lean::data::markdown::inline_cursor::InlineCursor;
use lean_types::lean::data::markdown::inline_cursor::InlineCursorApi;
use lean_types::lean::data::markdown::inline_source::InlineSource;
use lean_types::lean::data::markdown::inline_source::InlineSourceApi;
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::lean::data::markdown::lines::LinesApi;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `parseLinkLabel? cur`: the content of a link label (CommonMark §6.3) at `cur`, just after its
/// `[`: no blank line and no unescaped bracket inside, at least one non-whitespace character and
/// at most 999 characters. The label's lines and the cursor at its `]`.
pub fn parse_link_label(src: &Src, cur: Cur) -> Option<(Lines, Cur)> {
    let label_start = cur.start;
    let mut cur = cur;
    let mut len = 0;
    let mut saw_non_ws = false;
    let mut saw_newline = false;
    while len < 1000 {
        let Some(c) = cur.front_q(src) else { break };
        let next = cur.drop1(src);
        if c == '\\' && next.front_q(src).is_some_and(is_ascii_punctuation) {
            saw_non_ws = true;
            saw_newline = false;
            cur = next.drop1(src);
            len += 2;
        } else if c == ']' {
            if !saw_non_ws {
                return None;
            }
            return Some((src.lines_between(label_start, cur.start), cur));
        } else if c == '[' {
            return None;
        } else if let Some((_, after_ending)) = cur.parse_line_ending_q(src) {
            // A blank line in the label.
            if saw_newline {
                return None;
            }
            saw_newline = true;
            cur = after_ending;
            len += 1;
        } else {
            if c != ' ' && c != '\t' {
                saw_non_ws = true;
                saw_newline = false;
            }
            cur = next;
            len += 1;
        }
    }
    None
}

/// `skipRefDefDestGap cur`: the cursor past the spaces, tabs and at most one line ending between
/// a definition's `:` and its destination; none at a blank line (two line endings).
fn skip_ref_def_dest_gap(src: &Src, cur: Cur) -> Option<Cur> {
    let mut cur = cur;
    let mut endings_seen = 0;
    while let Some(c) = cur.front_q(src) {
        if c == ' ' || c == '\t' {
            cur = cur.drop1(src);
        } else if let Some((_, after_ending)) = cur.parse_line_ending_q(src) {
            endings_seen += 1;
            if endings_seen >= 2 {
                return None;
            }
            cur = after_ending;
        } else {
            break;
        }
    }
    Some(cur)
}

/// The cursor past the spaces and tabs at `cur`.
fn skip_blanks(src: &Src, cur: Cur) -> Cur {
    let mut cur = cur;
    while matches!(cur.front_q(src), Some(' ' | '\t')) {
        cur = cur.drop1(src);
    }
    cur
}

/// `consumeRefDefLineEnd cur`: the cursor past the spaces and tabs at `cur` and the line ending
/// after them, or at the end of the input; none when the line has other content.
fn consume_ref_def_line_end(src: &Src, cur: Cur) -> Option<Cur> {
    let cur = skip_blanks(src, cur);
    if cur.is_empty() {
        return Some(cur);
    }
    cur.parse_line_ending_q(src).map(|(_, after)| after)
}

/// `parseRefDefTitle? cur`: a definition's optional title after its destination, on the
/// destination's line after spaces or tabs or on the next line, with the spaces, tabs and line
/// ending after it; the title and the cursor after the line ending (or at the end of the input).
fn parse_ref_def_title(src: &Src, cur: Cur) -> Option<(LinkTitle, Cur)> {
    let p = skip_blanks(src, cur);
    let saw_ws = p != cur;
    let opener = match p.parse_line_ending_q(src) {
        Some((_, after_ending)) => skip_blanks(src, after_ending),
        None if saw_ws => p,
        None => return None,
    };
    let (title, after_title) = parse_link_title(src, opener)?;
    let after_eol = consume_ref_def_line_end(src, after_title)?;
    Some((title, after_eol))
}

/// `parseLinkRefDef? source start`: a link reference definition starting at `start` (at its
/// `[`: `InlineSource.ofLines` removed each line's leading spaces and tabs), and the position after
/// what it consumed.
pub fn parse_link_ref_def(src: &Src, start: usize) -> Option<(RefDef, usize)> {
    let cur = src.cursor(start, src.stop_pos());
    let ((oa, ob), cur) = cur.parse_char_q(src, '[')?;
    let (label, cur) = parse_link_label(src, cur)?;
    let ((ca, cb), cur) = cur.parse_char_q(src, ']')?;
    let ((ka, kb), cur) = cur.parse_char_q(src, ':')?;
    let cur = skip_ref_def_dest_gap(src, cur)?;
    // The destination may be empty only when it is bracketed.
    let (destination, after_url) = parse_link_destination(src, cur)?;
    if destination.angles_q().get().is_none() && after_url.start == cur.start {
        return None;
    }
    // A title, or else none, in which case the destination must end the line.
    let (title_q, final_rest) = match parse_ref_def_title(src, after_url) {
        Some((t, rest)) => (LOption::some(t), rest),
        None => (LOption::none(), consume_ref_def_line_end(src, after_url)?),
    };
    let def = RefDef::mk(
        src.subslice(oa, ob),
        label,
        src.subslice(ca, cb),
        src.subslice(ka, kb),
        destination,
        title_q,
    );
    Some((def, final_rest.start))
}

/// `sourceFrom? source p`: the suffix of `source` from `p`, normalized again (which strips the
/// spaces and tabs at `p`), or none when only whitespace and line endings follow `p`.
fn source_from(s: &Slice, source: &InlineSource, p: usize) -> Option<InlineSource> {
    let b = crate::data::data::markdown::lines::slice_bytes(s);
    let mut kept: Vec<Subslice> = Vec::new();
    for line in source.lines().iter() {
        let (start, end) = (
            pos_offset(line.start_inclusive()),
            pos_offset(line.end_exclusive()),
        );
        if end <= p {
            continue;
        }
        if start < p {
            // `subsliceClamped p line.endExclusive`; a cut line that is only its line ending
            // contributes nothing.
            if line_ending_at(b, end, p) != Some(end) {
                kept.push(Subslice::mk(pos_at(p), line.end_exclusive().clone()));
            }
        } else {
            kept.push(line.clone());
        }
    }
    if kept.is_empty() {
        return None;
    }
    Some(inline_source_of_lines(s, Lines::mk(LArray::from_vec(kept))))
}

/// `extractRefDefs source`: the link reference definitions at the front of `source`, as
/// `linkRefDef` blocks, and the rest of the source (none when they consumed every line).
pub fn extract_ref_defs_from(s: &Slice, source: InlineSource) -> (Vec<Raw>, Option<InlineSource>) {
    let mut defs = Vec::new();
    let p = {
        let src = Src::new(s, &source);
        let mut p = src.start_pos();
        while p < src.stop_pos() {
            match parse_link_ref_def(&src, p) {
                None => break,
                Some((m, after)) => {
                    defs.push(Raw::link_ref_def(m));
                    p = after;
                }
            }
        }
        p
    };
    if defs.is_empty() {
        return (defs, Some(source));
    }
    let rest = source_from(s, &source, p);
    (defs, rest)
}

/// `parseLinkLabel? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseLinkLabel?", boxed)]
pub fn parse_link_label_q(s: &Slice, cur: InlineCursor) -> LOption<Prod<Lines, InlineCursor>> {
    let src = Src::new(s, cur.source());
    match parse_link_label(&src, Cur::of(&cur)) {
        Some((label, at)) => LOption::some(Prod::new(label, src.lean_cursor(at, cur.line()))),
        None => LOption::none(),
    }
}

/// `skipRefDefDestGap cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.RefDef.0.Lean.Markdown.skipRefDefDestGap",
    boxed
)]
pub fn skip_ref_def_dest_gap_q(s: &Slice, cur: InlineCursor) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    match skip_ref_def_dest_gap(&src, Cur::of(&cur)) {
        Some(after) => LOption::some(src.lean_cursor(after, cur.line())),
        None => LOption::none(),
    }
}

/// `consumeRefDefLineEnd cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.RefDef.0.Lean.Markdown.consumeRefDefLineEnd",
    boxed
)]
pub fn consume_ref_def_line_end_q(s: &Slice, cur: InlineCursor) -> LOption<InlineCursor> {
    let src = Src::new(s, cur.source());
    match consume_ref_def_line_end(&src, Cur::of(&cur)) {
        Some(after) => LOption::some(src.lean_cursor(after, cur.line())),
        None => LOption::none(),
    }
}

/// `parseRefDefTitle? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.RefDef.0.Lean.Markdown.parseRefDefTitle?",
    boxed
)]
pub fn parse_ref_def_title_q(
    s: &Slice,
    cur: InlineCursor,
) -> LOption<Prod<LinkTitle, InlineCursor>> {
    let src = Src::new(s, cur.source());
    match parse_ref_def_title(&src, Cur::of(&cur)) {
        Some((t, after)) => LOption::some(Prod::new(t, src.lean_cursor(after, cur.line()))),
        None => LOption::none(),
    }
}

/// `parseLinkRefDef? source start`.
#[lean_obj::lean_export("Lean.Markdown.parseLinkRefDef?", boxed)]
pub fn parse_link_ref_def_q(
    s: &Slice,
    source: InlineSource,
    start: SlicePos,
) -> LOption<Prod<RefDef, SlicePos>> {
    match parse_link_ref_def(&Src::new(s, &source), pos_offset(&start)) {
        Some((def, after)) => LOption::some(Prod::new(def, pos_at(after))),
        None => LOption::none(),
    }
}

/// `sourceFrom? source p`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.RefDef.0.Lean.Markdown.sourceFrom?",
    boxed
)]
pub fn source_from_q(s: &Slice, source: &InlineSource, p: SlicePos) -> LOption<InlineSource> {
    LOption::from_option(source_from(s, source, pos_offset(&p)))
}

/// `extractRefDefs source`.
#[lean_obj::lean_export("Lean.Markdown.extractRefDefs", boxed)]
pub fn extract_ref_defs(
    s: &Slice,
    source: InlineSource,
) -> Prod<LArray<Raw>, LOption<InlineSource>> {
    let (defs, rest) = extract_ref_defs_from(s, source);
    Prod::new(LArray::from_vec(defs), LOption::from_option(rest))
}
