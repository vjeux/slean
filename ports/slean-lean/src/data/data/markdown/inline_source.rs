//! Lean/Data/Markdown/InlineSource.lean (Lean v4.37.0, Apache 2.0).
//!
//! The lines of a paragraph or setext heading as the inline parser reads them: subslices of the
//! source without the prefixes of enclosing containers, each line but the last ending with its
//! line ending, and the last without its trailing whitespace (CommonMark §4.8). `ofLines`, which
//! normalizes a block's lines so, is the only way to build one.

use super::lines::{
    char_at, line_ending_at, lines_push, lines_singleton, pos_at, pos_offset, prev_offset,
    slice_bytes, subslice_clamped, trim_trailing_by,
};
use lean_obj::{LArray, Nat};
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::markdown::inline_source::InlineSource;
use lean_types::lean::data::markdown::inline_source::InlineSourceApi;
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::lean::data::markdown::lines::LinesApi;
use lean_types::prelude::*;
use slean_init::core_data::init::data::char::basic::char_is_whitespace;

/// `InlineSource.startPos src`: the first source position of `src`.
#[lean_obj::lean_export("Lean.Markdown.InlineSource.startPos", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn inline_source_start_pos(_s: &Slice, src: &InlineSource) -> SlicePos {
    src.lines().as_slice()[0].start_inclusive().clone()
}

/// `InlineSource.stopPos src`: one past the last source position of `src`.
#[lean_obj::lean_export("Lean.Markdown.InlineSource.stopPos", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn inline_source_stop_pos(_s: &Slice, src: &InlineSource) -> SlicePos {
    let lines = src.lines().as_slice();
    lines[lines.len() - 1].end_exclusive().clone()
}

/// `InlineSource.lineIndex src p`: the index of the first line that ends after `p`, which is the
/// line that contains `p` when some line does, and `src.lines.size` when none ends after `p`.
#[lean_obj::lean_export("Lean.Markdown.InlineSource.lineIndex", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn inline_source_line_index(_s: &Slice, src: &InlineSource, p: &SlicePos) -> Nat {
    inline_source_line_index_go(_s, src, p, Nat::small(0), Nat::small(src.lines().len()))
}

/// `src.lineIndex p` on an offset: the index of the first of the lines `lines` that ends after
/// the offset `p`.
pub fn line_index_at(lines: &[Subslice], p: usize) -> usize {
    line_index_in(lines, p, 0, lines.len())
}

/// `lineIndex.go`'s binary search for the first index in `[lo, hi)` whose line ends after `p`.
fn line_index_in(lines: &[Subslice], p: usize, mut lo: usize, mut hi: usize) -> usize {
    while lo < hi {
        let mid = (lo + hi) / 2;
        if p < pos_offset(lines[mid].end_exclusive()) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// `InlineSource.lineIndex.go lo hi`: binary search for the first index in `[lo, hi)` whose line
/// ends after `p` (`hi` is at most the number of lines).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.InlineSource.0.Lean.Markdown.InlineSource.lineIndex.go",
    erased = [5],
    boxed,
    red_arg(x1 borrowed, x2 borrowed, x3, x4),
    red_arg_boxed
)]
pub fn inline_source_line_index_go(
    _s: &Slice,
    src: &InlineSource,
    p: &SlicePos,
    lo: Nat,
    hi: Nat,
) -> Nat {
    if lo >= hi {
        return lo;
    }
    let lines = src.lines().as_slice();
    // `lo < hi ≤ src.lines.size`, so both are small.
    let lo = lo.to_small().unwrap_or(usize::MAX);
    let hi = hi.to_small().unwrap_or(usize::MAX).min(lines.len());
    Nat::small(line_index_in(lines, pos_offset(p), lo, hi))
}

/// `InlineSource.linesBetween src p1 p2`: the part of each line within `[p1, p2)`. A line whose
/// part is empty is included when `[p1, p2)` reaches it, so there is one part per source line the
/// content spans; when `p1` is past every line, the single subslice from `p1` to `p2`.
#[lean_obj::lean_export("Lean.Markdown.InlineSource.linesBetween", boxed)]
pub fn inline_source_lines_between(
    s: &Slice,
    src: &InlineSource,
    p1: SlicePos,
    p2: SlicePos,
) -> Lines {
    let lines = src.lines().as_slice();
    let i0 = line_index_at(lines, pos_offset(&p1));
    if i0 >= lines.len() {
        return lines_singleton(s, subslice_clamped(s, p1, p2));
    }
    let clip =
        |line: &Subslice| inline_source_lines_between_clip(s, p1.clone(), p2.clone(), line.clone());
    let mut out = lines_singleton(s, clip(&lines[i0]));
    for r in &lines[i0 + 1..] {
        if pos_offset(&p2) < pos_offset(r.start_inclusive()) {
            break;
        }
        out = lines_push(s, out, clip(r));
    }
    out
}

/// `linesBetween.clip line`: the part of `line` within `[p1, p2)`, without its line ending.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.InlineSource.0.Lean.Markdown.InlineSource.linesBetween.clip",
    boxed
)]
pub fn inline_source_lines_between_clip(
    s: &Slice,
    p1: SlicePos,
    p2: SlicePos,
    line: Subslice,
) -> Subslice {
    // `max p1 line.startInclusive` and `min (textEnd line) p2`.
    let start = line.start_inclusive();
    let lo = if pos_offset(&p1) <= pos_offset(start) {
        start.clone()
    } else {
        p1
    };
    let end = inline_source_lines_between_text_end(s, &line);
    let hi = if pos_offset(&end) <= pos_offset(&p2) {
        end
    } else {
        p2
    };
    subslice_clamped(s, lo, hi)
}

/// `linesBetween.textEnd line`: the end of the text of `line`, before its line ending if it has
/// one.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.InlineSource.0.Lean.Markdown.InlineSource.linesBetween.textEnd",
    boxed
)]
pub fn inline_source_lines_between_text_end(s: &Slice, line: &Subslice) -> SlicePos {
    let p = inline_source_lines_between_back(s, line, line.end_exclusive(), '\n');
    inline_source_lines_between_back(s, line, &p, '\r')
}

/// `linesBetween.back line p c`: steps `p` back over one `c`. When the character before `p` is
/// `c` and is within `line`, the position of that character; otherwise `p`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.InlineSource.0.Lean.Markdown.InlineSource.linesBetween.back",
    boxed
)]
pub fn inline_source_lines_between_back(
    s: &Slice,
    line: &Subslice,
    p: &SlicePos,
    c: char,
) -> SlicePos {
    let b = slice_bytes(s);
    match prev_offset(b, pos_offset(p)) {
        // `line.startInclusive ≤ q && q.get? == some c`
        Some(q)
            if pos_offset(line.start_inclusive()) <= q && q < b.len() && char_at(b, q).0 == c =>
        {
            pos_at(q)
        }
        _ => p.clone(),
    }
}

/// `skipSpaces input p`: the first position at or after `p` in `input` that is not a space or
/// tab.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.InlineSource.0.Lean.Markdown.InlineSource.skipSpaces",
    boxed
)]
pub fn inline_source_skip_spaces(s: &Slice, input: &Subslice, p: SlicePos) -> SlicePos {
    let b = slice_bytes(s);
    let end = pos_offset(input.end_exclusive());
    let start = pos_offset(&p);
    let mut i = start;
    while i < end {
        let (c, next) = char_at(b, i);
        if c == ' ' || c == '\t' {
            i = next;
        } else {
            break;
        }
    }
    if i == start { p } else { pos_at(i) }
}

/// `InlineSource.ofLines lines`: the inline source of a paragraph's lines, normalized as
/// CommonMark §4.8 requires: each line without its leading spaces and tabs, each line but the
/// last ending with the line ending that follows it in the source, and the last line without its
/// trailing whitespace.
#[lean_obj::lean_export("Lean.Markdown.InlineSource.ofLines", boxed)]
pub fn inline_source_of_lines(s: &Slice, lines: Lines) -> InlineSource {
    let lines = lines.to_array().as_slice();
    let count = lines.len();
    let b = slice_bytes(s);
    let mut out: Vec<Subslice> = lines
        .iter()
        .enumerate()
        .map(|(idx, line)| {
            let start = inline_source_skip_spaces(s, line, line.start_inclusive().clone());
            let end = line.end_exclusive();
            let stop = if idx + 1 < count {
                // `(parseLineEnding? s.toSubslice line.endExclusive).getD line.endExclusive`
                line_ending_at(b, b.len(), pos_offset(end)).map_or_else(|| end.clone(), pos_at)
            } else {
                end.clone()
            };
            subslice_clamped(s, start, stop)
        })
        .collect();
    let last = out.len() - 1;
    out[last] = trim_trailing_by(s, &out[last], char_is_whitespace);
    InlineSource::mk(LArray::from_vec(out))
}

/// `InlineSource.instInhabited`: `⟨ofLines (.singleton default)⟩`, from the empty subslice at
/// `s.endPos`.
#[lean_obj::lean_export("Lean.Markdown.InlineSource.instInhabited", boxed)]
pub fn inline_source_inst_inhabited(s: &Slice) -> Inhabited<InlineSource> {
    let end = pos_at(slice_bytes(s).len());
    let line = Subslice::mk(end.clone(), end);
    Inhabited::mk(inline_source_of_lines(s, lines_singleton(s, line)))
}
