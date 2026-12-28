//! Lean/Data/Markdown/Parser/Block.lean (Lean v4.37.0, Apache 2.0): the block parser, the first
//! of CommonMark's two passes. Each line is processed in turn: the open containers it continues
//! are matched, the others closed, and the rest of the line opens containers and a leaf block or
//! extends the open one. Link reference definitions are then extracted from the front of
//! paragraphs, and the document's reference table is built from them.
//!
//! The steps of a line run in `EStateM`: each returns `EStateM.Result`, whose error channel
//! carries the line's finished document (`finishLine`), as Lean's compiled code does.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::Result as EResult;
use lean_types::lean::data::markdown::block::ColumnsApi;
use lean_types::lean::data::markdown::block::FenceInfoApi;
use lean_types::lean::data::markdown::block::ListKindApi;
use lean_types::lean::data::markdown::block::RawApi;
use lean_types::lean::data::markdown::block::VerbatimLineApi;
use lean_types::lean::data::markdown::block::{
    BulletKind, Columns, FenceChar, FenceInfo, ListKind, ListKindView, OrderedDelim, Raw, RawView,
    VerbatimLine,
};
use lean_types::lean::data::markdown::inline::ExternalRefApi;
use lean_types::lean::data::markdown::inline::RefDefApi;
use lean_types::lean::data::markdown::inline::RefTargetApi;
use lean_types::lean::data::markdown::inline::{ExternalRef, LinkLabel, RefTarget};
use lean_types::lean::data::markdown::inline_source::InlineSource;
use lean_types::lean::data::markdown::parser::block::AtxHeadingMatchApi;
use lean_types::lean::data::markdown::parser::block::ContStateApi;
use lean_types::lean::data::markdown::parser::block::IndentedLineApi;
use lean_types::lean::data::markdown::parser::block::LineStateApi;
use lean_types::lean::data::markdown::parser::block::ListMarkerMatchApi;
use lean_types::lean::data::markdown::parser::block::ThematicBreakCheckApi;
use lean_types::lean::data::markdown::parser::block::{
    AtxHeadingMatch, ContState, IndentedLine, LineState, ListMarkerMatch, ThematicBreakCheck,
    ThematicBreakCheckView,
};
use lean_types::lean::data::markdown::parser::block_zipper::BlockZipperApi;
use lean_types::lean::data::markdown::parser::block_zipper::OpenLeafApi;
use lean_types::lean::data::markdown::parser::block_zipper::ZipperFrameApi;
use lean_types::lean::data::markdown::parser::block_zipper::{BlockZipper, OpenLeaf};
use lean_types::lean::data::markdown::parser::cursor::Cursor;
use lean_types::lean::data::markdown::parser::cursor::CursorApi;
use lean_types::lean::data::markdown::parser::html::HtmlBlockKind;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, Option as LOption, OptionApi, Prod, ProdApi};
use slean_rt::containers::HashMapExt;

use crate::data::data::markdown::block::{
    columns_space, columns_tab, columns_tab_width, ctor_idx, fence_char_of_char_q,
    fence_char_to_char, take_field,
};
use crate::data::data::markdown::lines::{
    char_at, line_ending_at, pos_at, pos_offset, prev_offset, slice_bytes,
};
use crate::data::data::markdown::parser::block_zipper as bz;
use crate::data::data::markdown::parser::{cursor, html, ref_def};
use crate::data::data::markdown::{inline, inline_cursor, inline_source, lines};

/// The result of a step of a line (`ProcessM`).
type LineResult<A> = EResult<BlockZipper, LineState, A>;
/// The result of a step of the container phase (`ContainerM`).
type ContResult<A> = EResult<BlockZipper, ContState, A>;
/// `Lean.Markdown.RefTable s`.
type RefTable = HashMap<LinkLabel, RefTarget>;

fn nat(n: usize) -> Nat {
    Nat::small(n)
}

/// `()`.
fn unit() -> Obj {
    Obj::boxed(0)
}

fn cols(n: usize) -> Columns {
    Columns::mk(nat(n))
}

/// `p.get?` at the offset `p` of a slice with bytes `b`: the character there, `none` at the end.
fn get_q(b: &[u8], p: usize) -> Option<char> {
    (p < b.len()).then(|| char_at(b, p).0)
}

/// `subsliceClamped a b` of offsets.
fn clamped(s: &Slice, a: usize, b: usize) -> Subslice {
    lines::subslice_clamped(s, pos_at(a), pos_at(b))
}

/// `c.front?`: the character at the cursor, if it is not at the end of the line.
fn front(s: &Slice, c: &Cursor) -> Option<char> {
    cursor::cursor_front_q(s, c)
        .get()
        .and_then(|b| char::from_u32(b.get()))
}

/// `c.isEmpty`.
fn is_empty(s: &Slice, c: &Cursor) -> bool {
    cursor::cursor_is_empty(s, c)
}

/// `c.next`.
fn next(s: &Slice, c: &Cursor) -> Cursor {
    cursor::cursor_next(s, c.clone())
}

/// `c.toEol`.
fn to_eol(s: &Slice, c: &Cursor) -> Subslice {
    cursor::cursor_to_eol(s, c.clone())
}

/// `c.isBlank`.
fn is_blank(s: &Slice, c: &Cursor) -> bool {
    cursor::cursor_is_blank(s, c.clone())
}

/// `c.verbatimLine`.
fn verbatim_line(s: &Slice, c: &Cursor) -> VerbatimLine {
    cursor::cursor_verbatim_line(s, c.clone())
}

/// `c.advanceWhile pred`: the cursor past the longest prefix of characters that satisfy `pred`,
/// and their count.
fn advance_while(
    s: &Slice,
    c: &Cursor,
    pred: impl Fn(char) -> bool + Send + Sync + 'static,
) -> (Cursor, usize) {
    let pred = Closure::from_fn(1, move |args| {
        let ch = args[0].unbox().and_then(|c| char::from_u32(c as u32));
        Obj::boxed(ch.is_some_and(&pred) as usize)
    });
    let mut r = cursor::cursor_advance_while(s.clone(), c.clone(), pred).into_obj();
    let after = Cursor::from_obj(take_field(&mut r, 0));
    let count = Nat::from_obj(take_field(&mut r, 1));
    (after, count.to_small().expect("a count of characters"))
}

/// The cursor at `p` with column `col`, no tab partly consumed.
fn at(c: &Cursor, p: usize, col: Columns) -> Cursor {
    Cursor::mk(pos_at(p), c.stop().clone(), col, false)
}

/// `countIndentCols c`: the cursor past the leading spaces and tabs (each tab crossed in full, to
/// the next tab stop) and the columns they span.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.countIndentCols",
    boxed
)]
pub fn count_indent_cols(s: &Slice, c: Cursor) -> Prod<Cursor, Columns> {
    let t = slice_bytes(s);
    let (mut c, mut n) = (c, cols(0));
    loop {
        let p = pos_offset(c.pos());
        if p >= pos_offset(c.stop()) {
            break;
        }
        let (ch, q) = char_at(t, p);
        if ch == ' ' {
            n = columns_space(&n);
            c = at(&c, q, columns_space(c.col()));
        } else if ch == '\t' {
            n = Columns::mk(n.count().add(columns_tab_width(c.col()).count()));
            c = at(&c, q, columns_tab(c.col()));
        } else {
            break;
        }
    }
    Prod::new(c, n)
}

/// `Cursor.skipIndent c`: the line at `c` after its indentation, with the indentation's width.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.Cursor.skipIndent",
    boxed
)]
pub fn cursor_skip_indent(s: &Slice, c: Cursor) -> IndentedLine {
    let mut r = count_indent_cols(s, c).into_obj();
    let after = Cursor::from_obj(take_field(&mut r, 0));
    IndentedLine::mk(after, Columns::from_obj(take_field(&mut r, 1)))
}

/// `consumeIndentCapped c maxCols`: up to `maxCols` columns of leading whitespace consumed; a tab
/// that would pass `maxCols` is split (CommonMark §2.2), its columns up to `maxCols` consumed and
/// the cursor left at it.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.consumeIndentCapped",
    boxed
)]
pub fn consume_indent_capped(s: &Slice, c: Cursor, max_cols: Columns) -> Prod<Cursor, Columns> {
    let t = slice_bytes(s);
    let (mut c, mut n) = (c, cols(0));
    loop {
        let p = pos_offset(c.pos());
        if p >= pos_offset(c.stop()) || n.count() >= max_cols.count() {
            break;
        }
        let (ch, q) = char_at(t, p);
        if ch == ' ' {
            n = columns_space(&n);
            c = at(&c, q, columns_space(c.col()));
        } else if ch == '\t' {
            let width = columns_tab_width(c.col());
            if n.count().add(width.count()) > *max_cols.count() {
                let rest = Columns::mk(max_cols.count().sub(n.count()));
                c = cursor::cursor_into_tab(s, c, &rest);
                n = max_cols.clone();
            } else {
                n = Columns::mk(n.count().add(width.count()));
                c = at(&c, q, columns_tab(c.col()));
            }
        } else {
            break;
        }
    }
    Prod::new(c, n)
}

/// `consumeIndentCapped c maxCols`, the pair taken apart.
fn consume_indent(s: &Slice, c: &Cursor, max_cols: &Columns) -> (Cursor, Columns) {
    let mut r = consume_indent_capped(s, c.clone(), max_cols.clone()).into_obj();
    let after = Cursor::from_obj(take_field(&mut r, 0));
    (after, Columns::from_obj(take_field(&mut r, 1)))
}

/// `countIndentCols c`, the pair taken apart.
fn count_indent(s: &Slice, c: &Cursor) -> (Cursor, Columns) {
    let mut r = count_indent_cols(s, c.clone()).into_obj();
    let after = Cursor::from_obj(take_field(&mut r, 0));
    (after, Columns::from_obj(take_field(&mut r, 1)))
}

/// `c.skipIndent`.
fn skip_indent(s: &Slice, c: &Cursor) -> IndentedLine {
    cursor_skip_indent(s, c.clone())
}

/// `indentedCodeLine c`: the line as a line of indented code, after four columns.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.indentedCodeLine",
    boxed
)]
pub fn indented_code_line(s: &Slice, c: Cursor) -> VerbatimLine {
    let (after, _) = consume_indent(s, &c, &cols(4));
    verbatim_line(s, &after)
}

/// `trimTrailingWs text`: without its trailing spaces and tabs.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.trimTrailingWs",
    boxed
)]
pub fn trim_trailing_ws(s: &Slice, text: Subslice) -> Subslice {
    lines::trim_trailing_by(s, &text, |c| c == ' ' || c == '\t')
}

/// `dropIndent line indent`: the start of `line` moved past up to `indent` leading spaces.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.dropIndent",
    boxed
)]
pub fn drop_indent(s: &Slice, line: Subslice, indent: &Nat) -> Subslice {
    let t = slice_bytes(s);
    let (mut p, stop) = (
        pos_offset(line.start_inclusive()),
        pos_offset(line.end_exclusive()),
    );
    let mut i = nat(0);
    while i < *indent {
        if p >= stop {
            break;
        }
        let (ch, q) = char_at(t, p);
        if ch != ' ' {
            break;
        }
        p = q;
        i = i.add(&nat(1));
    }
    clamped(s, p, stop)
}

/// `splitLines.go text p lineStart lines`: the lines from `p` on, `lineStart` the start of the
/// current one.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.splitLines.go",
    boxed
)]
pub fn split_lines_go(
    s: &Slice,
    text: &Subslice,
    p: SlicePos,
    line_start: SlicePos,
    lines: LArray<Subslice>,
) -> LArray<Subslice> {
    let b = slice_bytes(s);
    let stop = pos_offset(text.end_exclusive());
    let (mut p, mut line_start, mut lines) = (pos_offset(&p), pos_offset(&line_start), lines);
    loop {
        if p < stop {
            let (c, q) = char_at(b, p);
            if c == '\n' || c == '\r' {
                // `(parseLineEnding? text p).getD (p.next h)`
                let q = line_ending_at(b, stop, p).unwrap_or(q);
                lines = lines.push(clamped(s, line_start, p));
                (p, line_start) = (q, q);
            } else {
                p = q;
            }
        } else if line_start < p {
            return lines.push(clamped(s, line_start, p));
        } else {
            return lines;
        }
    }
}

/// `splitLines text`: `text`'s lines, each without its line ending (`\r\n`, `\r` or `\n`).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.splitLines",
    boxed
)]
pub fn split_lines(s: &Slice, text: Subslice) -> LArray<Subslice> {
    let start = text.start_inclusive().clone();
    split_lines_go(s, &text, start.clone(), start, LArray::new())
}

/// `parseAtxHeading? line`: the ATX heading (CommonMark §4.2) at `line`, its content without
/// its trailing whitespace and optional closing sequence.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseAtxHeading?",
    boxed
)]
pub fn parse_atx_heading_q(s: &Slice, line: IndentedLine) -> LOption<AtxHeadingMatch> {
    let c = line.after();
    if *line.indent().count() > nat(3) {
        return LOption::none();
    }
    let hash_start = pos_offset(c.pos());
    // Up to 7 hashes are counted, so 7 or more fall through the `count ≤ 6` guard.
    let (mut rest, mut count) = (c.clone(), 0);
    while front(s, &rest) == Some('#') && count < 7 {
        count += 1;
        rest = next(s, &rest);
    }
    if !(count > 0 && count <= 6) {
        return LOption::none();
    }
    if let Some(ch) = front(s, &rest)
        && ch != ' '
        && ch != '\t'
    {
        return LOption::none();
    }
    let hashes = clamped(s, hash_start, pos_offset(rest.pos()));
    let (after_gap, _) = count_indent(s, &rest);
    let content_start = pos_offset(after_gap.pos());
    let mut content = trim_trailing_ws(s, to_eol(s, &after_gap));
    let t = slice_bytes(s);
    let content_end = pos_offset(content.end_exclusive());
    let mut close_start = content_end;
    while content_start < close_start {
        match prev_offset(t, close_start) {
            Some(q) if get_q(t, q) == Some('#') => close_start = q,
            _ => break,
        }
    }
    let mut close_hashes = LOption::none();
    if close_start < content_end {
        if close_start == content_start {
            close_hashes = LOption::some(clamped(s, close_start, content_end));
            content = clamped(s, content_start, close_start);
        } else if let Some(before_close) = prev_offset(t, close_start) {
            let cb = get_q(t, before_close);
            if cb == Some(' ') || cb == Some('\t') {
                close_hashes = LOption::some(clamped(s, close_start, content_end));
                content = trim_trailing_ws(s, clamped(s, content_start, close_start));
            }
        }
    }
    LOption::some(AtxHeadingMatch::mk(
        nat(count),
        hashes,
        content,
        close_hashes,
    ))
}

/// `checkThematicBreak line`: whether `line` is a thematic break (CommonMark §4.1), or where its
/// scan failed.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.checkThematicBreak",
    boxed
)]
pub fn check_thematic_break(s: &Slice, line: IndentedLine) -> ThematicBreakCheck {
    let c = line.after();
    if *line.indent().count() > nat(3) {
        return ThematicBreakCheck::not_candidate();
    }
    let Some(marker) = front(s, c) else {
        return ThematicBreakCheck::not_candidate();
    };
    if marker != '*' && marker != '-' && marker != '_' {
        return ThematicBreakCheck::not_candidate();
    }
    let (mut rest, mut markers) = (c.clone(), 0usize);
    loop {
        let Some(ch) = front(s, &rest) else { break };
        if ch == marker {
            markers += 1;
            rest = next(s, &rest);
        } else if ch == ' ' || ch == '\t' {
            rest = next(s, &rest);
        } else {
            return ThematicBreakCheck::fails_at(rest.pos().clone());
        }
    }
    if markers >= 3 {
        ThematicBreakCheck::is_break()
    } else {
        ThematicBreakCheck::fails_at(rest.pos().clone())
    }
}

/// `isThematicBreak line`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.isThematicBreak",
    boxed
)]
pub fn is_thematic_break(s: &Slice, line: IndentedLine) -> bool {
    matches!(
        check_thematic_break(s, line).view(),
        ThematicBreakCheckView::IsBreak
    )
}

/// `parseSetextUnderline? line`: a setext heading underline (CommonMark §4.3), its level and its
/// marker sequence.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseSetextUnderline?",
    boxed
)]
pub fn parse_setext_underline_q(s: &Slice, line: IndentedLine) -> LOption<Prod<Nat, Subslice>> {
    let c = line.after();
    if *line.indent().count() > nat(3) {
        return LOption::none();
    }
    let Some(marker) = front(s, c).filter(|&m| m == '=' || m == '-') else {
        return LOption::none();
    };
    let (after_sequence, _) = advance_while(s, c, move |ch| ch == marker);
    let (after_ws, _) = advance_while(s, &after_sequence, |ch| ch == ' ' || ch == '\t');
    if !is_empty(s, &after_ws) {
        return LOption::none();
    }
    let level = if marker == '=' { 1 } else { 2 };
    let underline = clamped(s, pos_offset(c.pos()), pos_offset(after_sequence.pos()));
    LOption::some(Prod::new(nat(level), underline))
}

/// `parseFenceOpen? line`: an opening code fence (CommonMark §4.5), its info and the fence.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseFenceOpen?",
    boxed
)]
pub fn parse_fence_open_q(s: &Slice, line: IndentedLine) -> LOption<Prod<FenceInfo, Subslice>> {
    let c = line.after();
    if *line.indent().count() > nat(3) {
        return LOption::none();
    }
    let Some(fence_char) =
        front(s, c).and_then(|ch| fence_char_of_char_q(ch).get().map(|b| b.get()))
    else {
        return LOption::none();
    };
    let fc = fence_char_to_char(fence_char);
    let fence_start = pos_offset(c.pos());
    let (after_fence, count) = advance_while(s, c, move |ch| ch == fc);
    if count < 3 {
        return LOption::none();
    }
    let open_fence = clamped(s, fence_start, pos_offset(after_fence.pos()));
    let (after_ws, _) = advance_while(s, &after_fence, |ch| ch == ' ' || ch == '\t');
    let info = trim_trailing_ws(s, to_eol(s, &after_ws));
    let t = slice_bytes(s);
    let (b, e) = (
        pos_offset(info.start_inclusive()),
        pos_offset(info.end_exclusive()),
    );
    // A backtick fence's info string may not contain backticks.
    if fence_char == FenceChar::Backtick && t[b.min(e)..e].contains(&b'`') {
        return LOption::none();
    }
    let info_string = if b >= e {
        LOption::none()
    } else {
        LOption::some(info)
    };
    let info = FenceInfo::mk(fence_char, nat(count), line.indent().clone(), info_string);
    LOption::some(Prod::new(info, open_fence))
}

/// `parseFenceClose? line info`: a closing fence of `info`'s character, at least as long as the
/// opener and followed only by spaces or tabs.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseFenceClose?",
    boxed
)]
pub fn parse_fence_close_q(s: &Slice, line: IndentedLine, info: &FenceInfo) -> LOption<Subslice> {
    let c = line.after();
    if *line.indent().count() > nat(3) {
        return LOption::none();
    }
    let fc = fence_char_to_char(info.fence_char());
    if front(s, c) != Some(fc) {
        return LOption::none();
    }
    let (after_fence, count) = advance_while(s, c, move |ch| ch == fc);
    if nat(count) < *info.fence_len() || !is_blank(s, &after_fence) {
        return LOption::none();
    }
    LOption::some(clamped(
        s,
        pos_offset(c.pos()),
        pos_offset(after_fence.pos()),
    ))
}

/// `parseBlockquoteMarker? line`: a `>` and the cursor past it and its optional space (one column
/// of a tab, CommonMark §2.2).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseBlockquoteMarker?",
    boxed
)]
pub fn parse_blockquote_marker_q(s: &Slice, line: IndentedLine) -> LOption<Prod<Subslice, Cursor>> {
    let c = line.after();
    if *line.indent().count() > nat(3) || front(s, c) != Some('>') {
        return LOption::none();
    }
    let after_marker = next(s, c);
    let marker = clamped(s, pos_offset(c.pos()), pos_offset(after_marker.pos()));
    let after = match front(s, &after_marker) {
        Some(' ') => next(s, &after_marker),
        // A tab that spans one column is crossed in full; otherwise one of its columns is
        // consumed.
        Some('\t') if *columns_tab_width(after_marker.col()).count() == nat(1) => {
            next(s, &after_marker)
        }
        Some('\t') => cursor::cursor_into_tab(s, after_marker, &cols(1)),
        _ => after_marker,
    };
    LOption::some(Prod::new(marker, after))
}

/// `parseListMarker?`'s `determineContent afterMarker`: the cursor past the whitespace the item's
/// marker absorbs (CommonMark §5.2): 1 to 4 columns, or one when the line is empty after the marker
/// or the content is indented code.
fn determine_content(s: &Slice, after_marker: &Cursor) -> Option<Cursor> {
    if is_empty(s, after_marker) {
        return Some(
            after_marker
                .clone()
                .with_col(columns_space(after_marker.col())),
        );
    }
    let next_c = front(s, after_marker)?;
    if next_c != ' ' && next_c != '\t' {
        return None;
    }
    let (after_ws, ws) = count_indent(s, after_marker);
    let absorb = if is_empty(s, &after_ws) || *ws.count() >= nat(5) {
        cols(1)
    } else {
        ws
    };
    Some(consume_indent(s, after_marker, &absorb).0)
}

/// `parseListMarker? line`: a bullet or ordered list marker, the cursor past it and the item's
/// content column.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseListMarker?",
    boxed
)]
pub fn parse_list_marker_q(s: &Slice, line: IndentedLine) -> LOption<ListMarkerMatch> {
    let c = line.after();
    if *line.indent().count() > nat(3) {
        return LOption::none();
    }
    // The content column is measured from the column before the indentation.
    let initial_col = c.col().count().sub(line.indent().count());
    let Some(ch) = front(s, c) else {
        return LOption::none();
    };
    let item = |after_marker: Cursor, kind: ListKind| {
        let Some(after) = determine_content(s, &after_marker) else {
            return LOption::none();
        };
        let content_column = Columns::mk(after.col().count().sub(&initial_col));
        let marker = clamped(s, pos_offset(c.pos()), pos_offset(after_marker.pos()));
        LOption::some(ListMarkerMatch::mk(marker, after, kind, content_column))
    };
    if ch == '*' || ch == '-' || ch == '+' {
        let kind = match ch {
            '*' => BulletKind::Star,
            '-' => BulletKind::Hyphen,
            _ => BulletKind::Plus,
        };
        return item(next(s, c), ListKind::bullet(kind));
    }
    if ch.is_ascii_digit() {
        // An ordered list marker has 1 to 9 digits; up to 10 are counted.
        let (mut rest, mut digits, mut value) = (c.clone(), 0, nat(0));
        while digits < 10 {
            let Some(digit) = front(s, &rest).filter(char::is_ascii_digit) else {
                break;
            };
            value = value.mul(&nat(10)).add(&nat(digit as usize - '0' as usize));
            digits += 1;
            rest = next(s, &rest);
        }
        if digits == 0 || digits > 9 {
            return LOption::none();
        }
        let delim = match front(s, &rest) {
            Some('.') => OrderedDelim::Dot,
            Some(')') => OrderedDelim::Rparen,
            _ => return LOption::none(),
        };
        return item(next(s, &rest), ListKind::ordered(value, delim));
    }
    LOption::none()
}

/// `parseHtmlBlockStart? line`: the kind of the HTML block (CommonMark §4.6) that `line` starts.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseHtmlBlockStart?",
    boxed
)]
pub fn parse_html_block_start_q(s: &Slice, line: IndentedLine) -> LOption<Boxed<HtmlBlockKind>> {
    let kind = html_block_start(s, &line);
    LOption::from_option(kind.map(Boxed::new))
}

fn html_block_start(s: &Slice, line: &IndentedLine) -> Option<HtmlBlockKind> {
    let c = line.after();
    if *line.indent().count() > nat(3) || front(s, c) != Some('<') {
        return None;
    }
    let starts_with = |c: &Cursor, needle: &str| {
        html::starts_with_ascii(s, to_eol(s, c), &LString::new(needle), false)
    };
    let after_lt = next(s, c);
    match front(s, &after_lt) {
        Some('!') => {
            let after_bang = next(s, &after_lt);
            if starts_with(&after_bang, "--") {
                return Some(HtmlBlockKind::Comment);
            }
            if starts_with(&after_bang, "[CDATA[") {
                return Some(HtmlBlockKind::Cdata);
            }
            front(s, &after_bang)
                .is_some_and(|c| c.is_ascii_alphabetic())
                .then_some(HtmlBlockKind::Declaration)
        }
        Some('?') => Some(HtmlBlockKind::ProcessingInstruction),
        _ => {
            let is_closing = front(s, &after_lt) == Some('/');
            let name_start = if is_closing {
                next(s, &after_lt)
            } else {
                after_lt.clone()
            };
            if !front(s, &name_start).is_some_and(|c| c.is_ascii_alphabetic()) {
                return None;
            }
            let (after_name, _) = advance_while(s, &name_start, |c| c.is_ascii_alphanumeric());
            let name = clamped(
                s,
                pos_offset(name_start.pos()),
                pos_offset(after_name.pos()),
            );
            let delimited = matches!(front(s, &after_name), None | Some(' ' | '\t' | '>'));
            if !is_closing && delimited && html::is_raw_text_tag_name(s, name.clone()) {
                return Some(HtmlBlockKind::RawText);
            }
            if html::is_block_tag_name(s, name) && (delimited || starts_with(&after_name, "/>")) {
                return Some(HtmlBlockKind::BlockTag);
            }
            let rest = clamped(s, pos_offset(after_lt.pos()), pos_offset(c.stop()));
            let src = inline_source::inline_source_of_lines(s, lines::lines_singleton(s, rest));
            let start = inline_source::inline_source_start_pos(s, &src);
            let stop = inline_source::inline_source_stop_pos(s, &src);
            let cur = inline_cursor::inline_source_cursor(s, src, start, stop);
            html::parse_complete_tag_line_q(s, cur)
                .get()
                .is_some()
                .then_some(HtmlBlockKind::CompleteTag)
        }
    }
}

/// `listMarkerInterruptsParagraph after kind`: an empty item cannot interrupt a paragraph, and an
/// ordered one only when it starts at `1` (CommonMark §5.2).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.listMarkerInterruptsParagraph",
    boxed
)]
pub fn list_marker_interrupts_paragraph(s: &Slice, after: Cursor, kind: &ListKind) -> bool {
    !cursor::cursor_is_blank(s, after)
        && match kind.view() {
            ListKindView::Ordered { start, .. } => *start == nat(1),
            ListKindView::Bullet { .. } => true,
            ListKindView::_Phantom(never, _) => match never {},
        }
}

/// `isInterrupt line`: whether `line` begins a block rather than paragraph text, which decides
/// lazy continuation (CommonMark §5.1).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.isInterrupt",
    boxed
)]
pub fn is_interrupt(s: &Slice, line: IndentedLine) -> bool {
    is_empty(s, line.after())
        || parse_blockquote_marker_q(s, line.clone()).get().is_some()
        || parse_list_marker_q(s, line.clone()).get().is_some()
        || parse_atx_heading_q(s, line.clone()).get().is_some()
        || parse_fence_open_q(s, line.clone()).get().is_some()
        || html_block_start(s, &line).is_some_and(html::html_block_kind_interrupts_paragraph)
        || is_thematic_break(s, line)
}

// ---- Processing lines ----

/// A step's value and state, or the document that finished the line.
fn split<S: Value, A: Value>(
    r: EResult<BlockZipper, S, A>,
) -> std::result::Result<(A, S), BlockZipper> {
    let ok = r.as_obj().tag() == Some(0);
    let mut o = r.into_obj();
    let x = take_field(&mut o, 0);
    if ok {
        Ok((A::from_obj(x), S::from_obj(take_field(&mut o, 1))))
    } else {
        Err(BlockZipper::from_obj(x))
    }
}

/// A step's value and state, or, when it finished the line, its result as the result of the
/// steps that follow it (an error's value type is free).
fn then<S: Value, A: Value, B: Value>(
    r: EResult<BlockZipper, S, A>,
) -> std::result::Result<(A, S), EResult<BlockZipper, S, B>> {
    if r.as_obj().tag() != Some(0) {
        return Err(lean_obj::retype(r));
    }
    let mut o = r.into_obj();
    let a = A::from_obj(take_field(&mut o, 0));
    Ok((a, S::from_obj(take_field(&mut o, 1))))
}

/// `pure ()` in state `st`.
fn done<S: Value>(st: S) -> EResult<BlockZipper, S, Obj> {
    EResult::ok(unit(), st)
}

/// The state's zipper and cursor, taken apart.
fn parts(st: LineState) -> (BlockZipper, Cursor) {
    let mut o = st.into_obj();
    let z = BlockZipper::from_obj(take_field(&mut o, 0));
    (z, Cursor::from_obj(take_field(&mut o, 1)))
}

/// `modify fun st => { st with zipper := f st.zipper }`.
fn modify_zipper(st: LineState, f: impl FnOnce(BlockZipper) -> BlockZipper) -> LineState {
    st.update_zipper(f)
}

/// `takeState`: the state, and an empty zipper left in the monad so that the zipper's arrays are
/// extended in place.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.takeState",
    boxed,
    red_arg(x1)
)]
pub fn take_state(s: &Slice, st: LineState) -> LineResult<LineState> {
    let left = LineState::mk(bz::block_zipper_empty(s), st.cursor().clone());
    EResult::ok(st, left)
}

/// `ContainerM.takeState`: as `takeState`, the count of matched containers reset.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.ContainerM.takeState",
    boxed,
    red_arg(x1)
)]
pub fn container_m_take_state(s: &Slice, st: ContState) -> ContResult<ContState> {
    let left = LineState::mk(
        bz::block_zipper_empty(s),
        st.to_line_state().cursor().clone(),
    );
    EResult::ok(st, ContState::mk(left, nat(0)))
}

/// `finishLine z`: `throw z` (the instance's `throw`).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.finishLine",
    erased = [1, 2],
    boxed,
    red_arg(x3, x4)
)]
pub fn finish_line(_s: &Slice, inst: Obj, z: BlockZipper) -> Obj {
    let throw = inst
        .ctor()
        .expect("a `MonadExcept` instance")
        .field(0)
        .clone();
    lean_obj::closure::Closure::from_obj(throw).into_apply2(Obj::boxed(0), z.into_obj())
}

/// `finishLineWith f`: the line finished with `f` of the zipper, which is taken out first.
fn finish_line_with(
    s: &Slice,
    st: LineState,
    f: impl FnOnce(BlockZipper) -> BlockZipper,
) -> LineResult<Obj> {
    let (z, cursor) = parts(st);
    EResult::error(f(z), LineState::mk(bz::block_zipper_empty(s), cursor))
}

/// `finishLineWith f`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.finishLineWith",
    boxed,
    red_arg(x1, x2)
)]
pub fn finish_line_with_export(s: &Slice, f: Closure, st: LineState) -> LineResult<Obj> {
    finish_line_with(s, st, |z| BlockZipper::from_obj(f.apply1(z.into_obj())))
}

/// `ContainerM.finishLineWith f`.
fn container_finish_line_with(
    s: &Slice,
    st: ContState,
    f: impl FnOnce(BlockZipper) -> BlockZipper,
) -> ContResult<Obj> {
    let line_state = LineState::from_obj(take_field(&mut st.into_obj(), 0));
    let (z, cursor) = parts(line_state);
    let left = ContState::mk(LineState::mk(bz::block_zipper_empty(s), cursor), nat(0));
    EResult::error(f(z), left)
}

/// `ContainerM.finishLineWith f`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.ContainerM.finishLineWith",
    boxed,
    red_arg(x1, x2)
)]
pub fn container_m_finish_line_with(s: &Slice, f: Closure, st: ContState) -> ContResult<Obj> {
    container_finish_line_with(s, st, |z| BlockZipper::from_obj(f.apply1(z.into_obj())))
}

/// `runContainerM act`: `act` run from the line's state with no container matched, then the
/// count it matched; a line it finishes is finished.
fn run_container_m_with(
    s: &Slice,
    st: LineState,
    act: impl FnOnce(ContState) -> ContResult<Obj>,
) -> LineResult<Nat> {
    let cursor = st.cursor().clone();
    let r = act(ContState::mk(st, nat(0)));
    let ok = r.as_obj().tag() == Some(0);
    let mut o = r.into_obj();
    if ok {
        let mut st = take_field(&mut o, 1);
        let line_state = LineState::from_obj(take_field(&mut st, 0));
        EResult::ok(Nat::from_obj(take_field(&mut st, 1)), line_state)
    } else {
        let z = BlockZipper::from_obj(take_field(&mut o, 0));
        EResult::error(z, LineState::mk(bz::block_zipper_empty(s), cursor))
    }
}

/// `runContainerM act`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.runContainerM",
    boxed,
    red_arg(x1, x2)
)]
pub fn run_container_m(s: &Slice, act: Closure, st: LineState) -> LineResult<Nat> {
    run_container_m_with(s, st, |cs| ContResult::from_obj(act.apply1(cs.into_obj())))
}

/// `continueContainers`: the cursor advanced past the markers of the containers that the line
/// continues, from the outermost: a blockquote's `>` (pushed onto its markers), a list item's
/// indentation up to its content column (all of a blank line's whitespace).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.continueContainers",
    boxed
)]
pub fn continue_containers(s: &Slice, st: ContState) -> ContResult<Obj> {
    let matched0 = st.matched().to_small().expect("a count of frames");
    let (mut z, mut c) = parts(LineState::from_obj(take_field(&mut st.into_obj(), 0)));
    let mut matched = matched0;
    while matched < z.spine().len() {
        // The item's content column, `none` for a blockquote (read without holding the frame, so
        // that its markers are extended in place).
        let content_column = {
            let container = z.spine().as_slice()[matched].container().as_obj();
            let c = container.ctor().expect("a container");
            (c.tag() != 0).then(|| Columns::from_obj(c.field(2).clone()))
        };
        match content_column {
            None => {
                let r = parse_blockquote_marker_q(s, skip_indent(s, &c));
                let Some(r) = r.get() else { break };
                z = bz::block_zipper_push_blockquote_marker(s, z, &nat(matched), r.fst().clone());
                c = r.snd().clone();
            }
            Some(content_column) => {
                // A line indented to the item's content column continues the item; so does a
                // blank line indented less, all of whose whitespace is consumed.
                let (after, consumed) = consume_indent(s, &c, &content_column);
                if consumed.count() >= content_column.count() {
                    c = after;
                } else if is_blank(s, &c) {
                    c = count_indent(s, &c).0;
                } else {
                    break;
                }
            }
        }
        matched += 1;
    }
    done(ContState::mk(LineState::mk(z, c), nat(matched)))
}

/// The open leaf when it is a paragraph, its lines.
fn open_paragraph(z: &BlockZipper) -> Option<&lean_types::lean::data::markdown::lines::Lines> {
    let leaf = z.open_leaf_q().get()?;
    match leaf.view() {
        lean_types::lean::data::markdown::parser::block_zipper::OpenLeafView::Paragraph {
            lines,
        } => Some(lines),
        _ => None,
    }
}

/// `trySetextHeading`: the open paragraph closed as a heading when the line is a setext underline
/// (CommonMark §4.3); the link reference definitions at its front become blocks before it, and a
/// paragraph of only definitions leaves the underline as a new paragraph.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.trySetextHeading"
)]
pub fn try_setext_heading(s: Slice, st: ContState) -> ContResult<Obj> {
    let s = &s;
    let ls = st.to_line_state();
    if nat(ls.zipper().spine().len()) != *st.matched() {
        return done(st);
    }
    let Some(lines) = open_paragraph(ls.zipper()).cloned() else {
        return done(st);
    };
    let cursor = ls.cursor().clone();
    let Some(underline) = parse_setext_underline_q(s, skip_indent(s, &cursor))
        .get()
        .cloned()
    else {
        return done(st);
    };
    let line = to_eol(s, &cursor);
    let mut r =
        ref_def::extract_ref_defs(s, inline_source::inline_source_of_lines(s, lines)).into_obj();
    let defs = LArray::<Raw>::from_obj(take_field(&mut r, 0));
    let residual = LOption::<InlineSource>::from_obj(take_field(&mut r, 1));
    container_finish_line_with(s, st, |z| {
        let mut z = z.with_open_leaf_q(LOption::none());
        for d in defs.iter() {
            z = bz::block_zipper_add_block(s, z, d.clone());
        }
        match residual.get() {
            None => {
                let leaf = OpenLeaf::paragraph(lines::lines_singleton(s, line));
                bz::block_zipper_open_leaf(s, z, leaf)
            }
            Some(residual) => {
                let (level, underline) = (underline.fst().clone(), underline.snd().clone());
                let block = Raw::setext_heading(level, residual.clone(), underline);
                bz::block_zipper_add_block(s, z, block)
            }
        }
    })
}

/// `tryLazyContinuation`: a line that some containers did not continue lazily continues the open
/// paragraph when it does not open another block.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.tryLazyContinuation",
    boxed
)]
pub fn try_lazy_continuation(s: &Slice, st: ContState) -> ContResult<Obj> {
    let ls = st.to_line_state();
    if nat(ls.zipper().spine().len()) <= *st.matched() || open_paragraph(ls.zipper()).is_none() {
        return done(st);
    }
    let cursor = ls.cursor().clone();
    if is_interrupt(s, skip_indent(s, &cursor)) {
        return done(st);
    }
    let line = to_eol(s, &cursor);
    container_finish_line_with(s, st, |z| bz::block_zipper_extend_paragraph(s, z, line))
}

/// `closeNonContinuingContainers.closeAbove matched z`: containers closed until at most `matched`
/// spine frames remain.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.closeNonContinuingContainers.closeAbove",
    boxed
)]
pub fn close_non_continuing_containers_close_above(
    s: &Slice,
    matched: &Nat,
    z: BlockZipper,
) -> BlockZipper {
    let mut z = z;
    while nat(z.spine().len()) > *matched {
        z = bz::block_zipper_close_container(s, z);
    }
    z
}

/// `closeNonContinuingContainers matched`: the open containers the line is not part of closed,
/// innermost first.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.closeNonContinuingContainers",
    boxed
)]
pub fn close_non_continuing_containers(s: &Slice, matched: &Nat, st: LineState) -> LineResult<Obj> {
    done(modify_zipper(st, |z| {
        close_non_continuing_containers_close_above(s, matched, z)
    }))
}

/// The open leaf, if any.
fn open_leaf(st: &LineState) -> Option<&OpenLeaf> {
    st.zipper().open_leaf_q().get()
}

/// `consumeFencedCode`: an open fenced code block takes the line, closed by a matching fence or
/// extended by the line without up to the opening fence's indentation (CommonMark §4.5).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.consumeFencedCode",
    boxed
)]
pub fn consume_fenced_code(s: &Slice, st: LineState) -> LineResult<Obj> {
    let info = match open_leaf(&st).map(|l| l.view()) {
        Some(
            lean_types::lean::data::markdown::parser::block_zipper::OpenLeafView::FencedCode {
                info,
                ..
            },
        ) => info.clone(),
        _ => return done(st),
    };
    let cursor = st.cursor().clone();
    match parse_fence_close_q(s, skip_indent(s, &cursor), &info).get() {
        Some(close) => {
            let close = close.clone();
            finish_line_with(s, st, |z| {
                let z = bz::block_zipper_close_fenced_code(s, z, close);
                bz::block_zipper_record_content_line(s, z)
            })
        }
        None => {
            let (after, _) = consume_indent(s, &cursor, info.open_indent());
            let line = verbatim_line(s, &after);
            finish_line_with(s, st, |z| {
                let z = bz::block_zipper_extend_fenced_code(s, z, line);
                bz::block_zipper_record_content_line(s, z)
            })
        }
    }
}

/// `consumeHtmlBlock`: an open HTML block takes the line verbatim until its end condition is met
/// (CommonMark §4.6); for the kinds that end before a blank line, the blank line closes it and the
/// line goes on.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.consumeHtmlBlock",
    boxed
)]
pub fn consume_html_block(s: &Slice, st: LineState) -> LineResult<Obj> {
    let kind = match open_leaf(&st).map(|l| l.view()) {
        Some(lean_types::lean::data::markdown::parser::block_zipper::OpenLeafView::Html {
            kind,
            ..
        }) => kind,
        _ => return done(st),
    };
    let cursor = st.cursor().clone();
    if html::html_block_kind_ends_at_blank_line(kind) {
        if is_blank(s, &cursor) {
            return done(modify_zipper(st, |z| bz::block_zipper_close_leaf(s, z)));
        }
        let line = verbatim_line(s, &cursor);
        return finish_line_with(s, st, |z| {
            bz::block_zipper_record_content_line(s, bz::block_zipper_extend_html(s, z, line))
        });
    }
    let line = verbatim_line(s, &cursor);
    if html::html_block_kind_end_condition_met(s, kind, line.source()) {
        finish_line_with(s, st, |z| {
            let z = bz::block_zipper_close_leaf(s, bz::block_zipper_extend_html(s, z, line));
            bz::block_zipper_record_content_line(s, z)
        })
    } else if is_blank(s, &cursor) {
        finish_line_with(s, st, |z| {
            bz::block_zipper_record_blank_line(s, bz::block_zipper_extend_html(s, z, line))
        })
    } else {
        finish_line_with(s, st, |z| {
            bz::block_zipper_record_content_line(s, bz::block_zipper_extend_html(s, z, line))
        })
    }
}

/// `consumeIndentedCode`: an open indented code block takes a line indented four or more columns
/// and records a blank line provisionally; another line closes it and goes on.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.consumeIndentedCode",
    boxed
)]
pub fn consume_indented_code(s: &Slice, st: LineState) -> LineResult<Obj> {
    let is_code = open_leaf(&st).is_some_and(|l| l.as_obj().tag() == Some(2));
    if !is_code {
        return done(st);
    }
    let cursor = st.cursor().clone();
    let line = skip_indent(s, &cursor);
    if is_empty(s, line.after()) {
        let code = indented_code_line(s, cursor);
        return finish_line_with(s, st, |z| {
            bz::block_zipper_record_blank_line(
                s,
                bz::block_zipper_indented_code_add_blank(s, z, code),
            )
        });
    }
    if *line.indent().count() >= nat(4) {
        let code = indented_code_line(s, cursor);
        return finish_line_with(s, st, |z| {
            bz::block_zipper_record_content_line(
                s,
                bz::block_zipper_indented_code_add_line(s, z, code),
            )
        });
    }
    done(modify_zipper(st, |z| bz::block_zipper_close_leaf(s, z)))
}

/// `openContainerPrefixes line`: as many blockquote and list-item prefixes as the line gives,
/// opened in order; whether a list item was opened, and the rest of the line. A thematic break
/// takes precedence over a list marker (`* * *`).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.openContainerPrefixes",
    boxed
)]
pub fn open_container_prefixes(
    s: &Slice,
    line: IndentedLine,
    st: LineState,
) -> LineResult<Prod<Boxed<bool>, IndentedLine>> {
    let (mut line, mut st) = (line, st);
    let mut opened = false;
    // Where the last thematic break scan failed: a scan from before it fails there too, so a long
    // `- - - …` prefix is not scanned again from each marker.
    let mut failed_at: Option<usize> = None;
    loop {
        if !failed_at.is_some_and(|q| pos_offset(line.after().pos()) < q) {
            match check_thematic_break(s, line.clone()).view() {
                ThematicBreakCheckView::IsBreak => break,
                ThematicBreakCheckView::FailsAt { pos } => failed_at = Some(pos_offset(pos)),
                _ => {}
            }
        }
        if let Some(r) = parse_blockquote_marker_q(s, line.clone()).get() {
            let (marker, after) = (r.fst().clone(), r.snd().clone());
            let (z, _) = parts(st);
            let z = bz::block_zipper_open_blockquote(s, z, LArray::from_vec(vec![marker]));
            st = LineState::mk(z, after.clone());
            line = skip_indent(s, &after);
        } else if let Some(m) = parse_list_marker_q(s, line.clone()).get() {
            // An open paragraph is the innermost block here: every container the line does not
            // continue is closed.
            let interrupting_para = open_paragraph(st.zipper()).is_some();
            if interrupting_para
                && !list_marker_interrupts_paragraph(s, m.after().clone(), m.kind())
            {
                break;
            }
            let (z, _) = parts(st);
            let z = bz::block_zipper_open_item(
                s,
                z,
                m.kind().clone(),
                m.marker().clone(),
                m.content_column().clone(),
            );
            st = LineState::mk(z, m.after().clone());
            opened = true;
            line = skip_indent(s, m.after());
        } else {
            break;
        }
    }
    EResult::ok(Prod::new(Boxed::new(opened), line), st)
}

/// `finishThematicBreak`: a thematic break for the line, which is finished.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.finishThematicBreak",
    boxed
)]
pub fn finish_thematic_break(s: &Slice, st: LineState) -> LineResult<Obj> {
    let line = trim_trailing_ws(s, to_eol(s, skip_indent(s, st.cursor()).after()));
    finish_line_with(s, st, |z| {
        bz::block_zipper_add_block(s, z, Raw::thematic_break(line))
    })
}

/// `finishBlankLine openedListItemThisLine`: a blank line (CommonMark §4.9) ends the open paragraph
/// and an item with no content yet, unless the item's marker is on this line.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.finishBlankLine",
    boxed
)]
pub fn finish_blank_line(
    s: &Slice,
    opened_list_item_this_line: bool,
    st: LineState,
) -> LineResult<Obj> {
    finish_line_with(s, st, |z| {
        let mut z = bz::block_zipper_close_leaf(s, z);
        if !opened_list_item_this_line {
            let empty_item = z.spine().as_slice().last().is_some_and(|f| {
                f.container().as_obj().tag() == Some(1)
                    && crate::data::data::markdown::parser::children::children_is_empty(
                        s,
                        f.children(),
                    )
            });
            if empty_item {
                z = bz::block_zipper_close_container(s, z);
            }
        }
        // An item may begin with one blank line (CommonMark §5.2): when the marker is alone on its
        // line, that line precedes the item's first block and leaves the list tight.
        if opened_list_item_this_line {
            bz::block_zipper_record_content_line(s, z)
        } else {
            bz::block_zipper_record_blank_line(s, z)
        }
    })
}

/// `tryAtxHeading line`: an ATX heading (CommonMark §4.2), added, finishes the line.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.tryAtxHeading",
    boxed
)]
pub fn try_atx_heading(s: &Slice, line: IndentedLine, st: LineState) -> LineResult<Obj> {
    let Some(m) = parse_atx_heading_q(s, line).get().cloned() else {
        return done(st);
    };
    let content =
        inline_source::inline_source_of_lines(s, lines::lines_singleton(s, m.content().clone()));
    let block = Raw::atx_heading(
        m.level().clone(),
        m.hashes().clone(),
        content,
        m.close_hashes().clone(),
    );
    finish_line_with(s, st, |z| bz::block_zipper_add_block(s, z, block))
}

/// `tryFencedCodeOpener line`: an opening code fence (CommonMark §4.5) opens the block and
/// finishes the line.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.tryFencedCodeOpener",
    boxed
)]
pub fn try_fenced_code_opener(s: &Slice, line: IndentedLine, st: LineState) -> LineResult<Obj> {
    let Some(r) = parse_fence_open_q(s, line).get().cloned() else {
        return done(st);
    };
    let leaf = OpenLeaf::fenced_code(r.fst().clone(), r.snd().clone(), LArray::new());
    finish_line_with(s, st, |z| bz::block_zipper_open_leaf(s, z, leaf))
}

/// `tryHtmlBlockOpener line`: an HTML block (CommonMark §4.6) opened, or added at once when its
/// first line meets its end condition; a complete-tag block cannot interrupt a paragraph.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.tryHtmlBlockOpener",
    boxed
)]
pub fn try_html_block_opener(s: &Slice, line: IndentedLine, st: LineState) -> LineResult<Obj> {
    let cursor = st.cursor().clone();
    let Some(kind) = html_block_start(s, &line) else {
        return done(st);
    };
    if open_paragraph(st.zipper()).is_some() && !html::html_block_kind_interrupts_paragraph(kind) {
        return done(st);
    }
    let line = verbatim_line(s, &cursor);
    if html::html_block_kind_end_condition_met(s, kind, line.source()) {
        let block = Raw::html(LArray::from_vec(vec![line]));
        finish_line_with(s, st, |z| bz::block_zipper_add_block(s, z, block))
    } else {
        let leaf = OpenLeaf::html(kind, LArray::from_vec(vec![line]));
        finish_line_with(s, st, |z| bz::block_zipper_open_leaf(s, z, leaf))
    }
}

/// `tryIndentedCodeOpener line`: a line indented four or more columns opens indented code, unless
/// a leaf (a paragraph, CommonMark §4.4) is open.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.tryIndentedCodeOpener",
    boxed
)]
pub fn try_indented_code_opener(s: &Slice, line: IndentedLine, st: LineState) -> LineResult<Obj> {
    if !(*line.indent().count() >= nat(4) && open_leaf(&st).is_none()) {
        return done(st);
    }
    let code = indented_code_line(s, st.cursor().clone());
    let leaf = OpenLeaf::indented_code(LArray::from_vec(vec![code]), LArray::new());
    finish_line_with(s, st, |z| bz::block_zipper_open_leaf(s, z, leaf))
}

/// `emitParagraph`: the line extends the open paragraph or starts one.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.emitParagraph",
    boxed
)]
pub fn emit_paragraph(s: &Slice, st: LineState) -> LineResult<Obj> {
    let line = to_eol(s, st.cursor());
    if open_paragraph(st.zipper()).is_some() {
        finish_line_with(s, st, |z| bz::block_zipper_extend_paragraph(s, z, line))
    } else {
        let leaf = OpenLeaf::paragraph(lines::lines_singleton(s, line));
        finish_line_with(s, st, |z| bz::block_zipper_open_leaf(s, z, leaf))
    }
}

/// `openLeafBlock openedListItemThisLine line`: the line finished by the leaf block it begins,
/// decided by its indentation and first character, or by a paragraph.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.openLeafBlock",
    boxed
)]
pub fn open_leaf_block(
    s: &Slice,
    opened_list_item_this_line: bool,
    line: IndentedLine,
    st: LineState,
) -> LineResult<Obj> {
    let Some(c) = front(s, line.after()) else {
        return finish_blank_line(s, opened_list_item_this_line, st);
    };
    let r = if *line.indent().count() >= nat(4) {
        try_indented_code_opener(s, line, st)
    } else if c == '#' {
        try_atx_heading(s, line, st)
    } else if c == '`' || c == '~' {
        try_fenced_code_opener(s, line, st)
    } else if c == '<' {
        try_html_block_opener(s, line, st)
    } else if (c == '*' || c == '-' || c == '_') && is_thematic_break(s, line) {
        finish_thematic_break(s, st)
    } else {
        done(st)
    };
    match then(r) {
        Ok((_, st)) => emit_paragraph(s, st),
        Err(finished) => finished,
    }
}

/// `processLine z line`: the zipper after the line: the containers it continues matched, the
/// others closed, then open leaves consumed, container prefixes opened and the leaf it begins.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.processLine",
    boxed
)]
pub fn process_line(s: &Slice, z: BlockZipper, line: Subslice) -> BlockZipper {
    let init = LineState::mk(z, cursor::cursor_of_line(s, &line));
    match line_steps(s, init) {
        Ok(st) => parts(st).0,
        Err(z) => z,
    }
}

/// `processLine`'s pipeline: its final state, or the zipper a step finished the line with.
fn line_steps(s: &Slice, st: LineState) -> std::result::Result<LineState, BlockZipper> {
    let (matched, st) = split(run_container_m_with(s, st, |cs| container_steps(s, cs)))?;
    let (_, st) = split(close_non_continuing_containers(s, &matched, st))?;
    let (_, st) = split(consume_fenced_code(s, st))?;
    let (_, st) = split(consume_html_block(s, st))?;
    let (_, st) = split(consume_indented_code(s, st))?;
    let line = skip_indent(s, st.cursor());
    let (r, st) = split(open_container_prefixes(s, line, st))?;
    let (opened, line) = (r.fst().get(), r.snd().clone());
    split(open_leaf_block(s, opened, line, st)).map(|(_, st)| st)
}

/// `processLine`'s container phase: `continueContainers; trySetextHeading; tryLazyContinuation`.
fn container_steps(s: &Slice, cs: ContState) -> ContResult<Obj> {
    let cs = match then(continue_containers(s, cs)) {
        Ok((_, cs)) => cs,
        Err(finished) => return finished,
    };
    let cs = match then(try_setext_heading(s.clone(), cs)) {
        Ok((_, cs)) => cs,
        Err(finished) => return finished,
    };
    try_lazy_continuation(s, cs)
}

/// `parseBlocksRaw s indent`: the block structure of `s`, up to `indent` leading spaces of each
/// line skipped.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.parseBlocksRaw",
    boxed
)]
pub fn parse_blocks_raw(s: &Slice, indent: &Nat) -> LArray<Raw> {
    let whole = clamped(s, 0, slice_bytes(s).len());
    let mut z = bz::block_zipper_empty(s);
    for line in split_lines(s, whole).iter() {
        z = process_line(s, z, drop_indent(s, line.clone(), indent));
    }
    bz::block_zipper_finalize(s, z)
}

/// `postProcessRefDefs blocks`: the link reference definitions at the front of each paragraph
/// extracted as `linkRefDef` blocks, in source order.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.postProcessRefDefs",
    boxed
)]
pub fn post_process_ref_defs(s: &Slice, blocks: &LArray<Raw>) -> LArray<Raw> {
    let mut out: LArray<Raw> = LArray::new();
    for b in blocks.iter() {
        match b.view() {
            RawView::Paragraph { content } => {
                let mut r = ref_def::extract_ref_defs(s, content.clone()).into_obj();
                let defs = LArray::<Raw>::from_obj(take_field(&mut r, 0));
                let residual = LOption::<InlineSource>::from_obj(take_field(&mut r, 1));
                for d in defs.iter() {
                    out = out.push(d.clone());
                }
                if let Some(residual) = residual.get() {
                    out = out.push(Raw::paragraph(residual.clone()));
                }
            }
            RawView::Blockquote { markers, children } => {
                let children = post_process_ref_defs(s, children);
                out = out.push(Raw::blockquote(markers.clone(), children));
            }
            RawView::List { kind, tight, items } => {
                let items = post_process_ref_defs(s, items);
                out = out.push(Raw::list(kind.clone(), tight, items));
            }
            RawView::ListItem { marker, children } => {
                let children = post_process_ref_defs(s, children);
                out = out.push(Raw::list_item(marker.clone(), children));
            }
            _ => out = out.push(b.clone()),
        }
    }
    out
}

/// `buildRefTable.go bs`: the document's definitions, an earlier one of a label taking precedence.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.buildRefTable.go",
    boxed
)]
pub fn build_ref_table_go(s: &Slice, bs: &LArray<Raw>, table: RefTable) -> Prod<Obj, RefTable> {
    Prod::new(unit(), ref_table_of(s, bs, table))
}

fn ref_table_of(s: &Slice, bs: &LArray<Raw>, mut table: RefTable) -> RefTable {
    for b in bs.iter() {
        match b.view() {
            RawView::LinkRefDef { m } => {
                let label = inline::normalize_label(s, m.label());
                table = table.insert_if_new(label, RefTarget::in_document(m.clone()));
            }
            RawView::Blockquote { children, .. } | RawView::ListItem { children, .. } => {
                table = ref_table_of(s, children, table);
            }
            RawView::List { items, .. } => table = ref_table_of(s, items, table),
            _ => {}
        }
    }
    table
}

/// `buildRefTable blocks externalRefs`: the reference table of the document's definitions and of
/// `externalRefs`, whose labels are normalized (the lexicographically least of a label's spellings
/// winning). A document's definition takes precedence over an external one unless the external
/// one has `overrideDocument`.
#[lean_obj::lean_export("Lean.Markdown.buildRefTable", boxed)]
pub fn build_ref_table(
    s: &Slice,
    blocks: &LArray<Raw>,
    external_refs: &HashMap<LString, ExternalRef>,
) -> RefTable {
    let in_document = ref_table_of(s, blocks, RefTable::empty());
    let mut sorted: Vec<(LString, ExternalRef)> = slean_rt::containers::hash_map::raw::fold(
        external_refs.obj(),
        Vec::new(),
        |mut acc, k, v| {
            acc.push((
                LString::cast_ref(k).clone(),
                ExternalRef::cast_ref(v).clone(),
            ));
            acc
        },
    );
    slean_base::sort::qsort(&mut sorted, |a, b| a.0.as_bytes() < b.0.as_bytes());
    let mut external: HashMap<LinkLabel, ExternalRef> = HashMap::empty();
    for (label, r) in sorted {
        external = external.insert_if_new(inline::link_label_of_string(label), r);
    }
    external.fold(in_document, |table, label, r| {
        let target = RefTarget::external(r.clone());
        if r.override_document() {
            table.insert(label.clone(), target)
        } else {
            table.insert_if_new(label.clone(), target)
        }
    })
}

/// `parseBlocks s indent`: the complete block structure of `s`, up to `indent` leading spaces of
/// each line skipped.
#[lean_obj::lean_export("Lean.Markdown.parseBlocks", boxed)]
pub fn parse_blocks(s: &Slice, indent: &Nat) -> LArray<Raw> {
    post_process_ref_defs(s, &parse_blocks_raw(s, indent))
}

/// `ThematicBreakCheck.ctorIdx._impl`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.ThematicBreakCheck.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn thematic_break_check_ctor_idx_impl(_s: &Slice, x: &ThematicBreakCheck) -> Nat {
    ctor_idx(x.as_obj())
}
