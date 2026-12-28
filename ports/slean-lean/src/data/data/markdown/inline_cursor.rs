//! Lean/Data/Markdown/InlineCursor.lean (Lean v4.37.0, Apache 2.0).
//!
//! A cursor into an `InlineSource`, like a slice of one string: the index of the line that holds
//! its position, the position of the next character and the end of its input. `drop1` steps
//! over one character, skipping the gaps between lines (container prefixes and removed
//! indentation). `InlineContext` is the inline parser's reader context.
//!
//! The inline parser's ports run on [`Cur`], a cursor's fields as byte offsets, over [`Src`], the
//! source's bytes and lines; the exports convert at their boundary.

use crate::data::data::markdown::inline_source::{
    inline_source_lines_between, inline_source_of_lines, line_index_at,
};
use crate::data::data::markdown::lines::{
    char_at, line_ending_at, lines_singleton, pos_at, pos_offset, prev_offset, slice_bytes,
    subslice_clamped,
};
use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::{Inhabited, Monad};
use lean_types::lean::data::markdown::inline_cursor::InlineContextApi;
use lean_types::lean::data::markdown::inline_cursor::InlineCursorApi;
use lean_types::lean::data::markdown::inline_cursor::{InlineContext, InlineCursor};
use lean_types::lean::data::markdown::inline_source::InlineSource;
use lean_types::lean::data::markdown::inline_source::InlineSourceApi;
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};

type LOption<T> = lean_types::Option<T>;

/// An inline source as the cursors read it: the slice's bytes (a position of `s` is an offset
/// into them) and the source's lines.
pub struct Src<'a> {
    pub s: &'a Slice,
    pub src: &'a InlineSource,
    pub b: &'a [u8],
    pub lines: &'a [Subslice],
}

impl<'a> Src<'a> {
    pub fn new(s: &'a Slice, src: &'a InlineSource) -> Src<'a> {
        Src {
            s,
            src,
            b: slice_bytes(s),
            lines: src.lines().as_slice(),
        }
    }

    /// The start of line `i`, if there is one.
    pub fn line_start(&self, i: usize) -> Option<usize> {
        self.lines.get(i).map(|l| pos_offset(l.start_inclusive()))
    }

    /// The end of line `i`, if there is one.
    pub fn line_end(&self, i: usize) -> Option<usize> {
        self.lines.get(i).map(|l| pos_offset(l.end_exclusive()))
    }

    /// `src.startPos`: the start of the first line.
    pub fn start_pos(&self) -> usize {
        pos_offset(self.lines[0].start_inclusive())
    }

    /// `src.stopPos`: the end of the last line.
    pub fn stop_pos(&self) -> usize {
        pos_offset(self.lines[self.lines.len() - 1].end_exclusive())
    }

    /// `src.cursor startPos stopPos`.
    pub fn cursor(&self, start: usize, stop: usize) -> Cur {
        Cur {
            line: line_index_at(self.lines, start),
            start,
            stop,
        }
    }

    /// `src.linesBetween p1 p2`.
    pub fn lines_between(&self, p1: usize, p2: usize) -> Lines {
        inline_source_lines_between(self.s, self.src, pos_at(p1), pos_at(p2))
    }

    /// `p.get` at a position before the end of `s`.
    pub fn get(&self, p: usize) -> char {
        char_at(self.b, p).0
    }

    /// `p.get?`: the character at `p`, `none` at the end of `s`.
    pub fn get_q(&self, p: usize) -> Option<char> {
        (p < self.b.len()).then(|| char_at(self.b, p).0)
    }

    /// `p.next` at a position before the end of `s`.
    pub fn next(&self, p: usize) -> usize {
        char_at(self.b, p).1
    }

    /// `p.prev?`: the position before `p`, `none` at the start of `s`.
    pub fn prev_q(&self, p: usize) -> Option<usize> {
        prev_offset(self.b, p)
    }

    /// `(p.prev? >>= (·.get?))`: the character before `p`.
    pub fn char_before(&self, p: usize) -> Option<char> {
        self.prev_q(p).and_then(|q| self.get_q(q))
    }

    /// The subslice from `a` to `b` (`a ≤ b`).
    pub fn subslice(&self, a: usize, b: usize) -> Subslice {
        Subslice::mk(pos_at(a), pos_at(b))
    }

    /// `subsliceClamped a b`.
    pub fn clamped(&self, a: usize, b: usize) -> Subslice {
        subslice_clamped(self.s, pos_at(a), pos_at(b))
    }

    /// A Lean cursor of this source with `c`'s fields, `line` the line of the cursor `c` came
    /// from when `c.line` is past `usize`'s.
    pub fn lean_cursor(&self, c: Cur, line: &Nat) -> InlineCursor {
        let line = if c.line == usize::MAX {
            line.clone()
        } else {
            Nat::small(c.line)
        };
        InlineCursor::mk(self.src.clone(), line, pos_at(c.start), pos_at(c.stop))
    }
}

/// An `InlineCursor`'s line index and positions, as offsets. A line index that does not fit a
/// `usize` is `usize::MAX`, like any index past the last line: no operation changes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cur {
    pub line: usize,
    pub start: usize,
    pub stop: usize,
}

impl Cur {
    /// The fields of the Lean cursor `c`.
    pub fn of(c: &InlineCursor) -> Cur {
        Cur {
            line: c.line().to_small().unwrap_or(usize::MAX),
            start: pos_offset(c.start_pos()),
            stop: pos_offset(c.stop_pos()),
        }
    }

    /// `cur.isEmpty`: whether the input has been consumed, `stopPos ≤ startPos`.
    pub fn is_empty(self) -> bool {
        self.stop <= self.start
    }

    /// `cur.front?`: the character at the cursor, if input remains.
    pub fn front_q(self, src: &Src) -> Option<char> {
        if self.start < self.stop {
            src.get_q(self.start)
        } else {
            None
        }
    }

    /// `cur.front`: the character at the cursor, or `default` (`'A'`).
    pub fn front(self, src: &Src) -> char {
        self.front_q(src).unwrap_or('A')
    }

    /// `cur.toSubslice`'s bounds: the input after the cursor (`subsliceClamped`).
    pub fn rest(self) -> (usize, usize) {
        (self.start, self.stop.max(self.start))
    }

    /// `cur.charSubslice?`'s bounds: the character at the cursor, if input remains.
    pub fn char_subslice_q(self, src: &Src) -> Option<(usize, usize)> {
        (self.start < self.stop).then(|| (self.start, src.next(self.start)))
    }

    /// `cur.drop1`: the cursor one character further; at the end of a line, at the start of the
    /// next line.
    pub fn drop1(self, src: &Src) -> Cur {
        if self.start >= self.stop {
            return self;
        }
        let q = src.next(self.start);
        match src.line_end(self.line) {
            Some(end) if q < end => Cur { start: q, ..self },
            Some(_) => match src.line_start(self.line + 1) {
                Some(next) => Cur {
                    line: self.line + 1,
                    start: next,
                    ..self
                },
                None => Cur {
                    line: self.line + 1,
                    start: q,
                    ..self
                },
            },
            None => Cur { start: q, ..self },
        }
    }

    /// `cur.parseLineEnding?`: the line ending (`\r\n`, `\r` or `\n`) at the cursor, stopping at
    /// the end of the input, and the cursor after it.
    pub fn parse_line_ending_q(self, src: &Src) -> Option<((usize, usize), Cur)> {
        let (start, end) = self.rest();
        let stop = line_ending_at(src.b, end, start)?;
        let mut after = self.drop1(src);
        if after.start < stop {
            after = after.drop1(src);
        }
        Some(((start, stop.max(start)), after))
    }

    /// `cur.skipWhile p`: the cursor past the characters at its start that satisfy `p`.
    pub fn skip_while(self, src: &Src, p: impl Fn(char) -> bool) -> Cur {
        let mut cur = self;
        loop {
            let line_end = match src.line_end(cur.line) {
                Some(e) if e < cur.stop => e,
                _ => cur.stop,
            };
            let pos = skip_while_go(src, cur.start, line_end, &p);
            if pos < line_end || line_end == cur.stop {
                return Cur { start: pos, ..cur };
            }
            match src.prev_q(line_end) {
                Some(last) => cur = Cur { start: last, ..cur }.drop1(src),
                None => return cur,
            }
        }
    }

    /// `cur.parseChar? c`: the character `c` at the cursor and the cursor after it.
    pub fn parse_char_q(self, src: &Src, c: char) -> Option<((usize, usize), Cur)> {
        if self.front_q(src) != Some(c) {
            return None;
        }
        let sub = self.char_subslice_q(src)?;
        Some((sub, self.drop1(src)))
    }

    /// `cur.takeSequence c`: the cursor past the `c`s at its start, and their count.
    pub fn take_sequence(self, src: &Src, c: char) -> (Cur, usize) {
        let mut cur = self;
        let mut n = 0;
        while cur.front_q(src) == Some(c) {
            cur = cur.drop1(src);
            n += 1;
        }
        (cur, n)
    }
}

/// `skipWhile.go q lineEnd`: the first position in `[q, lineEnd)` whose character does not
/// satisfy `p`, or `lineEnd`.
fn skip_while_go(src: &Src, q: usize, line_end: usize, p: &impl Fn(char) -> bool) -> usize {
    let mut q = q;
    while q < line_end {
        let (c, next) = char_at(src.b, q);
        if !p(c) {
            break;
        }
        q = next;
    }
    q
}

/// A Lean `Char → Bool` as a Rust predicate.
pub fn char_pred(p: &Closure) -> impl Fn(char) -> bool + '_ {
    move |c| p.apply1(Obj::boxed(c as usize)).unbox() == Some(1)
}

/// `src.cursor startPos stopPos`: a cursor at `startPos` whose input ends at `stopPos`.
#[lean_obj::lean_export("Lean.Markdown.InlineSource.cursor", boxed, red_arg(x1, x2, x3))]
pub fn inline_source_cursor(
    _s: &Slice,
    src: InlineSource,
    start_pos: SlicePos,
    stop_pos: SlicePos,
) -> InlineCursor {
    let line = line_index_at(src.lines().as_slice(), pos_offset(&start_pos));
    InlineCursor::mk(src, Nat::small(line), start_pos, stop_pos)
}

/// `cur.isEmpty`: whether the input has been fully consumed.
#[lean_obj::lean_export(
    "Lean.Markdown.InlineCursor.isEmpty",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn inline_cursor_is_empty(_s: &Slice, cur: &InlineCursor) -> bool {
    Cur::of(cur).is_empty()
}

/// `cur.front?`: the character at the cursor, if input remains.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.front?", boxed)]
pub fn inline_cursor_front_q(s: &Slice, cur: &InlineCursor) -> LOption<Boxed<u32>> {
    match Cur::of(cur).front_q(&Src::new(s, cur.source())) {
        Some(c) => LOption::some(Boxed::new(c as u32)),
        None => LOption::none(),
    }
}

/// `cur.front`: the character at the cursor, or the default character (`'A'`).
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.front", boxed)]
pub fn inline_cursor_front(s: &Slice, cur: &InlineCursor) -> char {
    Cur::of(cur).front(&Src::new(s, cur.source()))
}

/// `cur.toSubslice`: the input after the cursor.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.toSubslice", boxed, red_arg(x1))]
pub fn inline_cursor_to_subslice(s: &Slice, cur: InlineCursor) -> Subslice {
    subslice_clamped(s, cur.start_pos().clone(), cur.stop_pos().clone())
}

/// `cur.charSubslice?`: the character at the cursor as a subslice, if input remains.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.charSubslice?", boxed)]
pub fn inline_cursor_char_subslice_q(s: &Slice, cur: &InlineCursor) -> LOption<Subslice> {
    let src = Src::new(s, cur.source());
    match Cur::of(cur).char_subslice_q(&src) {
        Some((a, b)) => LOption::some(src.subslice(a, b)),
        None => LOption::none(),
    }
}

/// `cur.drop1`: the cursor advanced by one character, at the end of a line to the start of the
/// next, skipping the gap between them.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.drop1", boxed)]
pub fn inline_cursor_drop1(s: &Slice, cur: InlineCursor) -> InlineCursor {
    let src = Src::new(s, cur.source());
    let c = Cur::of(&cur);
    let d = c.drop1(&src);
    if d == c {
        return cur;
    }
    src.lean_cursor(d, cur.line())
}

/// `cur.parseLineEnding?`: the line ending at `cur` as a subslice and the cursor after it.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.parseLineEnding?", boxed)]
pub fn inline_cursor_parse_line_ending_q(
    s: &Slice,
    cur: InlineCursor,
) -> LOption<Prod<Subslice, InlineCursor>> {
    let src = Src::new(s, cur.source());
    match Cur::of(&cur).parse_line_ending_q(&src) {
        Some(((a, b), after)) => LOption::some(Prod::new(
            src.subslice(a, b),
            src.lean_cursor(after, cur.line()),
        )),
        None => LOption::none(),
    }
}

/// `cur.skipWhile p`: the cursor past the characters at its start that satisfy `p`.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.skipWhile", boxed)]
pub fn inline_cursor_skip_while(s: &Slice, cur: InlineCursor, p: Closure) -> InlineCursor {
    let src = Src::new(s, cur.source());
    let c = Cur::of(&cur);
    let d = c.skip_while(&src, char_pred(&p));
    if d == c {
        return cur;
    }
    src.lean_cursor(d, cur.line())
}

/// `skipWhile.go q lineEnd`: the first position in `[q, lineEnd)` whose character does not
/// satisfy `p`, or `lineEnd`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.InlineCursor.0.Lean.Markdown.InlineCursor.skipWhile.go",
    boxed
)]
pub fn inline_cursor_skip_while_go(
    s: &Slice,
    p: Closure,
    q: SlicePos,
    line_end: &SlicePos,
) -> SlicePos {
    let b = slice_bytes(s);
    let (q, line_end) = (pos_offset(&q), pos_offset(line_end).min(b.len()));
    let pred = char_pred(&p);
    let mut q = q;
    while q < line_end {
        let (c, next) = char_at(b, q);
        if !pred(c) {
            break;
        }
        q = next;
    }
    pos_at(q)
}

/// `cur.parseChar? c`: `c` as a subslice and the cursor after it, when `cur` begins with `c`.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.parseChar?", boxed)]
pub fn inline_cursor_parse_char_q(
    s: &Slice,
    c: char,
    cur: InlineCursor,
) -> LOption<Prod<Subslice, InlineCursor>> {
    let src = Src::new(s, cur.source());
    match Cur::of(&cur).parse_char_q(&src, c) {
        Some(((a, b), after)) => LOption::some(Prod::new(
            src.subslice(a, b),
            src.lean_cursor(after, cur.line()),
        )),
        None => LOption::none(),
    }
}

/// `cur.takeSequence c`: the cursor past the `c`s at its start, and their count.
#[lean_obj::lean_export("Lean.Markdown.InlineCursor.takeSequence", boxed)]
pub fn inline_cursor_take_sequence(
    s: &Slice,
    c: char,
    cur: InlineCursor,
) -> Prod<InlineCursor, Nat> {
    inline_cursor_take_sequence_go(s, c, cur, Nat::small(0))
}

/// `takeSequence.go cur n`: the cursor past the `c`s at its start, and `n` plus their count.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.InlineCursor.0.Lean.Markdown.InlineCursor.takeSequence.go",
    boxed
)]
pub fn inline_cursor_take_sequence_go(
    s: &Slice,
    c: char,
    cur: InlineCursor,
    n: Nat,
) -> Prod<InlineCursor, Nat> {
    let src = Src::new(s, cur.source());
    let (d, k) = Cur::of(&cur).take_sequence(&src, c);
    if k == 0 {
        return Prod::new(cur, n);
    }
    Prod::new(src.lean_cursor(d, cur.line()), n.add(&Nat::small(k)))
}

/// `instInhabitedInlineCursor.default`: the cursor at the start of the default source (the
/// empty subslice at `s.endPos`, as one line), line 0, its input ending at the start.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInlineCursor.default", boxed)]
pub fn inst_inhabited_inline_cursor_default(s: &Slice) -> InlineCursor {
    let end = pos_at(slice_bytes(s).len());
    let src = inline_source_of_lines(s, lines_singleton(s, Subslice::mk(end.clone(), end)));
    InlineCursor::mk(src, Nat::small(0), pos_at(0), pos_at(0))
}

/// `instInhabitedInlineCursor`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInlineCursor", boxed)]
pub fn inst_inhabited_inline_cursor(s: &Slice) -> Inhabited<InlineCursor> {
    Inhabited::mk(inst_inhabited_inline_cursor_default(s))
}

/// `do return (← read).f` in `ReaderT (InlineContext s) m`, as compiled code runs it: `pure` of
/// the context, bound to `pure` of the field.
fn read_field(inst: &Monad<Obj>, ctx: &InlineContext, field: fn(&InlineContext) -> Obj) -> Obj {
    let d = Dict::new(inst);
    d.bind_with(
        d.pure(ctx.as_obj().clone()),
        vec![d.inst()],
        move |c, ctx| Dict::of(&c[0]).pure(field(InlineContext::cast_ref(&ctx))),
    )
}

/// `refTable`: the link reference definitions of the document.
#[lean_obj::lean_export(
    "Lean.Markdown.refTable",
    erased = [1],
    boxed,
    red_arg(x2, x3 borrowed),
    red_arg_boxed
)]
pub fn ref_table(_s: &Slice, inst: Monad<Obj>, a: &InlineContext) -> Obj {
    read_field(&inst, a, |c| c.refs().clone())
}

/// `inlineSource`: the content being parsed.
#[lean_obj::lean_export(
    "Lean.Markdown.inlineSource",
    erased = [1],
    boxed,
    red_arg(x2, x3 borrowed),
    red_arg_boxed
)]
pub fn inline_source(_s: &Slice, inst: Monad<Obj>, a: &InlineContext) -> Obj {
    read_field(&inst, a, |c| c.src().clone().into_obj())
}

/// `extensions`: the non-standard Markdown extensions that are enabled.
#[lean_obj::lean_export(
    "Lean.Markdown.extensions",
    erased = [1],
    boxed,
    red_arg(x2, x3 borrowed),
    red_arg_boxed
)]
pub fn extensions(_s: &Slice, inst: Monad<Obj>, a: &InlineContext) -> Obj {
    read_field(&inst, a, |c| Obj::boxed(c.extensions() as usize))
}
