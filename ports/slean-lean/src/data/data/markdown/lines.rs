//! Lean/Data/Markdown/Lines.lean (Lean v4.37.0, Apache 2.0).
//!
//! Source lines: the subslices of a slice `s` that the parser delimits (`s.Subslice`, two
//! positions of `s`), and `Lines s`, a nonempty array of them in source order (represented by its
//! array). A position `p : s.Pos` is a byte offset into `s`'s bytes: the helpers before the ports
//! read and make positions for every Markdown module. A port whose declaration has a `_redArg`
//! form without `s` never reads its `_s`, for which that form passes a placeholder.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::string::defs::SliceApi;
use lean_types::init::data::string::defs::SlicePosApi;
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::{Inhabited, PosRaw};
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::lean::data::markdown::lines::LinesApi;
use lean_types::prelude::*;
use slean_base::utf8;
use slean_rt::string as rt_string;

type LOption<T> = lean_types::Option<T>;

/// A raw position's byte offset (`byteIdx`); a valid position fits a `usize`.
fn raw_offset(p: &PosRaw) -> usize {
    p.byte_idx().to_small().unwrap_or(usize::MAX)
}

/// The bytes of `s`: its string's, from `s.startInclusive` to `s.endExclusive`. A position of
/// `s` is an offset into them, and their length is `s.endPos`'s.
pub fn slice_bytes(s: &Slice) -> &[u8] {
    let all = s.str().as_bytes();
    let b = raw_offset(s.start_inclusive().offset()).min(all.len());
    let e = raw_offset(s.end_exclusive().offset()).clamp(b, all.len());
    &all[b..e]
}

/// `p.offset.byteIdx`, the byte offset of a position of a slice.
pub fn pos_offset(p: &SlicePos) -> usize {
    raw_offset(p.offset())
}

/// The position of a slice at byte offset `i`.
pub fn pos_at(i: usize) -> SlicePos {
    SlicePos::mk(PosRaw::mk(Nat::small(i)))
}

/// `p.get h` and `(p.next h).offset` at the offset `i` of a position before the end of a slice's
/// bytes `b`: the character there and the offset after it.
pub fn char_at(b: &[u8], i: usize) -> (char, usize) {
    match utf8::decode(b, i) {
        Some((c, w)) => (char::from_u32(c).unwrap_or('A'), i + w),
        // Not a valid position: the runtime's default character, as `String.Slice.Pos.get!`.
        None => ('A', i + utf8::width(b[i])),
    }
}

/// `p.prev?` at the offset `i` of a position of a slice with bytes `b`: `none` at the start, else
/// the offset of the character before (`Slice.Pos.prevAux` steps back to the byte a character
/// starts with).
pub fn prev_offset(b: &[u8], i: usize) -> Option<usize> {
    let i = i.min(b.len());
    if i == 0 {
        return None;
    }
    let mut j = i - 1;
    while j > 0 && !utf8::starts(b[j]) {
        j -= 1;
    }
    Some(j)
}

/// The bytes of the subslice `sl` of `s`.
pub fn subslice_bytes<'a>(s: &'a Slice, sl: &Subslice) -> &'a [u8] {
    let b = slice_bytes(s);
    let e = pos_offset(sl.end_exclusive()).min(b.len());
    &b[pos_offset(sl.start_inclusive()).min(e)..e]
}

/// `sl.copy` (`sl.toSlice.copy`): the text of the subslice `sl` of `s`, extracted from `s`'s
/// string at their absolute offsets.
pub fn subslice_copy(s: &Slice, sl: &Subslice) -> LString {
    let base = raw_offset(s.start_inclusive().offset());
    let at = |p: &SlicePos| Nat::small(base.saturating_add(pos_offset(p)));
    rt_string::utf8_extract(s.str(), &at(sl.start_inclusive()), &at(sl.end_exclusive()))
}

/// `subsliceClamped a b`: the subslice from `a` to `b`, or the empty subslice at `a` when `b` is
/// before `a`.
#[lean_obj::lean_export("Lean.Markdown.subsliceClamped", boxed, red_arg(x1, x2))]
pub fn subslice_clamped(_s: &Slice, a: SlicePos, b: SlicePos) -> Subslice {
    if pos_offset(&a) <= pos_offset(&b) {
        Subslice::mk(a, b)
    } else {
        Subslice::mk(a.clone(), a)
    }
}

/// `parseLineEnding? input p` on offsets: at the offset `p` of a slice's bytes `b`, before
/// `end` (`input.endExclusive`), the offset after a line ending (`\r\n`, `\r` or `\n`).
pub fn line_ending_at(b: &[u8], end: usize, p: usize) -> Option<usize> {
    if p >= end {
        return None;
    }
    let (c, q) = char_at(b, p);
    match c {
        '\n' => Some(q),
        '\r' if q < end => {
            let (d, r) = char_at(b, q);
            Some(if d == '\n' { r } else { q })
        }
        '\r' => Some(q),
        _ => None,
    }
}

/// `parseLineEnding? input p`: the position after the line ending at `p` in `input`, which is
/// `\r\n`, `\r` or `\n` (CommonMark §2.1).
#[lean_obj::lean_export("Lean.Markdown.parseLineEnding?", boxed)]
pub fn parse_line_ending_q(s: &Slice, input: &Subslice, p: &SlicePos) -> LOption<SlicePos> {
    let end = pos_offset(input.end_exclusive());
    LOption::from_option(line_ending_at(slice_bytes(s), end, pos_offset(p)).map(pos_at))
}

/// `trimTrailing text p` for a predicate in Rust: `text` without the trailing characters that
/// satisfy `p`.
pub fn trim_trailing_by(s: &Slice, text: &Subslice, p: impl Fn(char) -> bool) -> Subslice {
    let b = slice_bytes(s);
    let start = pos_offset(text.start_inclusive());
    let mut stop = pos_offset(text.end_exclusive());
    while start < stop {
        match prev_offset(b, stop) {
            // `text.startInclusive ≤ q && Option.any p q.get?`
            Some(q) if start <= q && q < b.len() && p(char_at(b, q).0) => stop = q,
            _ => break,
        }
    }
    subslice_clamped(s, text.start_inclusive().clone(), pos_at(stop))
}

/// `trimTrailing text p`: `text` without the trailing characters that satisfy `p`.
#[lean_obj::lean_export("Lean.Markdown.trimTrailing", boxed)]
pub fn trim_trailing(s: &Slice, text: Subslice, p: Closure) -> Subslice {
    trim_trailing_by(s, &text, |c| {
        p.apply1(Obj::boxed(c as usize)).unbox() == Some(1)
    })
}

/// `Lines.singleton line`: a single line.
#[lean_obj::lean_export("Lean.Markdown.Lines.singleton", boxed, red_arg(x1))]
pub fn lines_singleton(_s: &Slice, line: Subslice) -> Lines {
    Lines::mk(LArray::from_vec(vec![line]))
}

/// `Lines.push lines line`: `lines` with `line` appended (in place when exclusive).
#[lean_obj::lean_export("Lean.Markdown.Lines.push", boxed, red_arg(x1, x2))]
pub fn lines_push(_s: &Slice, lines: Lines, line: Subslice) -> Lines {
    Lines::mk(LArray::<Subslice>::from_obj(lines.into_obj()).push(line))
}

/// `Lines.first lines`: the first line.
#[lean_obj::lean_export("Lean.Markdown.Lines.first", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn lines_first(_s: &Slice, lines: &Lines) -> Subslice {
    lines.to_array().as_slice()[0].clone()
}

/// `Lines.last lines`: the last line.
#[lean_obj::lean_export("Lean.Markdown.Lines.last", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn lines_last(_s: &Slice, lines: &Lines) -> Subslice {
    let a = lines.to_array().as_slice();
    a[a.len() - 1].clone()
}

/// `Lines.copy lines`: the text of each line.
#[lean_obj::lean_export("Lean.Markdown.Lines.copy", boxed)]
pub fn lines_copy(s: &Slice, lines: Lines) -> LArray<LString> {
    LArray::from_vec(
        lines
            .to_array()
            .iter()
            .map(|line| subslice_copy(s, line))
            .collect(),
    )
}

/// `Lines.text lines sep`: the text of the lines, joined by `sep` (`sep.intercalate`).
#[lean_obj::lean_export("Lean.Markdown.Lines.text", boxed)]
pub fn lines_text(s: &Slice, lines: Lines, sep: &LString) -> LString {
    let mut out = LString::new("");
    for (i, line) in lines_copy(s, lines).iter().enumerate() {
        if i > 0 {
            out = out.append(sep.as_str());
        }
        out = out.append(line.as_str());
    }
    out
}

/// `Lines.instInhabited`: `⟨singleton default⟩`, the empty subslice at `s.endPos`.
#[lean_obj::lean_export("Lean.Markdown.Lines.instInhabited", boxed)]
pub fn lines_inst_inhabited(s: &Slice) -> Inhabited<Lines> {
    let end = pos_at(slice_bytes(s).len());
    Inhabited::mk(lines_singleton(s, Subslice::mk(end.clone(), end)))
}

/// `span first last`: the subslice from the start of `first` to the end of `last`.
#[lean_obj::lean_export("Lean.Markdown.span", boxed, red_arg(x1, x2))]
pub fn span(_s: &Slice, first: Subslice, last: Subslice) -> Subslice {
    subslice_clamped(
        _s,
        first.start_inclusive().clone(),
        last.end_exclusive().clone(),
    )
}

/// `Lines.extent lines`: the subslice from the start of the first line to the end of the last.
#[lean_obj::lean_export("Lean.Markdown.Lines.extent", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn lines_extent(_s: &Slice, lines: &Lines) -> Subslice {
    span(_s, lines_first(_s, lines), lines_last(_s, lines))
}
