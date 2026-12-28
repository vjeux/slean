//! Lean/Data/Markdown/Parser/Emphasis.lean (Lean v4.37.0, Apache 2.0).
//!
//! Emphasis matching (CommonMark §6.2): the delimiter stack algorithm over the flat sequence of
//! tokens the tokenizer (`Parser.Inline`) produces, each a finished non-emphasis inline or a raw
//! `*`/`_` delimiter sequence (and, with the `latexMath` extension, a `$` sequence). Matched spans
//! become `.bold` or `.italic`, matched `$` pairs `.math`; unmatched delimiters are text.
//!
//! The algorithm runs on [`DState`], the `DelimiterMatchState` as Rust values; the exports of the
//! module's `DelimM` functions convert at their boundary.

use crate::data::data::markdown::inline_cursor::Src;
use crate::data::data::markdown::lines::{pos_at, pos_offset, slice_bytes, subslice_clamped};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::data::vector::basic::Vector;
use lean_types::init::data::vector::basic::VectorApi;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::markdown::inline::InlineApi;
use lean_types::lean::data::markdown::inline::MathContentApi;
use lean_types::lean::data::markdown::inline::{Inline, InlineView};
use lean_types::lean::data::markdown::inline_cursor::InlineContext;
use lean_types::lean::data::markdown::inline_cursor::InlineContextApi;
use lean_types::lean::data::markdown::parser::emphasis::DelimSequenceApi;
use lean_types::lean::data::markdown::parser::emphasis::DelimiterMatchStateApi;
use lean_types::lean::data::markdown::parser::emphasis::InlineTokApi;
use lean_types::lean::data::markdown::parser::emphasis::OpenerFrameApi;
use lean_types::lean::data::markdown::parser::emphasis::{
    DelimSequence, DelimiterMatchState, InlineTok, InlineTokView, OpenerFrame,
};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `n % 3`.
fn mod3(n: &Nat) -> usize {
    n.modulo(&Nat::small(3)).cut().min(2)
}

/// `p.nextn n`: `n` characters after `p`, stopping at the end of `s`.
fn nextn(b: &[u8], p: usize, n: &Nat) -> usize {
    let mut p = p;
    for () in n.cut().times() {
        if p >= b.len() {
            break;
        }
        p = crate::data::data::markdown::lines::char_at(b, p).1;
    }
    p
}

/// `delimiterSubslice p n`'s bounds: the `n` delimiter characters at `p`.
fn delimiter_bounds(b: &[u8], p: usize, n: &Nat) -> (usize, usize) {
    (p, nextn(b, p, n))
}

/// A `DelimSequence`: a run of `*`, `_` (or `$`) delimiter characters, classified by the
/// flanking rules. Its length is a number of any size, as are a frame's numbers and a state's: only a sequence that the
/// tokenizer made has as many characters.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Seq {
    pub start: usize,
    pub ch: char,
    pub orig_len: Nat,
    pub can_open: bool,
    pub can_close: bool,
}

impl Seq {
    /// The fields of the Lean sequence `d`.
    pub fn of(d: &DelimSequence) -> Seq {
        Seq {
            start: pos_offset(d.start_pos()),
            ch: char::from_u32(d.ch()).unwrap_or('A'),
            orig_len: d.orig_len().clone(),
            can_open: d.can_open(),
            can_close: d.can_close(),
        }
    }

    /// The Lean sequence of these fields.
    pub fn to_lean(&self) -> DelimSequence {
        DelimSequence::mk(
            pos_at(self.start),
            self.ch as u32,
            self.orig_len.clone(),
            self.can_open,
            self.can_close,
        )
    }
}

/// An `InlineTok`: a finished inline, or a delimiter sequence that awaits matching.
#[derive(Clone)]
pub enum Tok {
    Inline(Inline),
    Delim(Seq),
}

impl Tok {
    /// The Lean token `t`.
    pub fn of(t: &InlineTok) -> Tok {
        match t.view() {
            InlineTokView::Inline { i } => Tok::Inline(i.clone()),
            InlineTokView::Delim { seq } => Tok::Delim(Seq::of(seq)),
        }
    }

    /// The Lean token of this one.
    pub fn to_lean(&self) -> InlineTok {
        match self {
            Tok::Inline(i) => InlineTok::inline(i.clone()),
            Tok::Delim(seq) => InlineTok::delim(seq.to_lean()),
        }
    }
}

/// The tokens of a Lean token array.
pub fn toks_of(toks: &LArray<InlineTok>) -> Vec<Tok> {
    toks.iter().map(Tok::of).collect()
}

/// The Lean token array of `toks`.
pub fn toks_to_lean(toks: &[Tok]) -> LArray<InlineTok> {
    LArray::from_vec(toks.iter().map(Tok::to_lean).collect())
}

/// `pushTokText out textStart pos`: `out` with a `.text` token for `[textStart, pos)` when that
/// is nonempty.
pub fn push_tok_text(out: &mut Vec<Tok>, text_start: usize, pos: usize) {
    if text_start < pos {
        out.push(Tok::Inline(text_inline((text_start, pos))));
    }
}

/// An `OpenerFrame`: an opening delimiter sequence on the stack whose characters have not all
/// been matched; its still-unmatched characters are a text inline of the output at `out_idx`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Frame {
    ch: char,
    start: usize,
    orig_len: Nat,
    remaining: Nat,
    can_close: bool,
    out_idx: Nat,
}

impl Frame {
    fn of(f: &OpenerFrame) -> Frame {
        Frame {
            ch: char::from_u32(f.ch()).unwrap_or('A'),
            start: pos_offset(f.start_pos()),
            orig_len: f.orig_len().clone(),
            remaining: f.remaining().clone(),
            can_close: f.can_close(),
            out_idx: f.out_idx().clone(),
        }
    }

    fn to_lean(&self) -> OpenerFrame {
        OpenerFrame::mk(
            self.ch as u32,
            pos_at(self.start),
            self.orig_len.clone(),
            self.remaining.clone(),
            self.can_close,
            self.out_idx.clone(),
        )
    }

    /// `instInhabitedOpenerFrame.default`.
    fn default() -> Frame {
        Frame {
            ch: 'A',
            start: 0,
            orig_len: Nat::small(0),
            remaining: Nat::small(0),
            can_close: false,
            out_idx: Nat::small(0),
        }
    }
}

/// The `DelimiterMatchState`: the delimiter stack (innermost last), the inlines emitted so far
/// (the openers' text included), the pending math openers (position, length and output index of
/// each), and, per kind of closer (`bottomKey`), the stack index the search for its opener starts
/// above.
struct DState {
    delimiters: Vec<Frame>,
    output: Vec<Inline>,
    math_openers: Vec<(usize, Nat, Nat)>,
    openers_bottom: [Nat; 12],
}

impl DState {
    /// `DelimiterMatchState.empty`.
    fn empty() -> DState {
        DState {
            delimiters: Vec::new(),
            output: Vec::new(),
            math_openers: Vec::new(),
            openers_bottom: std::array::from_fn(|_| Nat::small(0)),
        }
    }

    fn of(st: &DelimiterMatchState) -> DState {
        // (a `Vector Nat 12`: its size is a proof's)
        let bottoms = st.openers_bottom().to_array();
        DState {
            delimiters: st.delimiters().iter().map(Frame::of).collect(),
            output: st.output().iter().cloned().collect(),
            math_openers: st
                .math_openers()
                .iter()
                .map(|m| {
                    let rest = m.snd();
                    (pos_offset(m.fst()), rest.fst().clone(), rest.snd().clone())
                })
                .collect(),
            openers_bottom: std::array::from_fn(|k| bottoms.as_slice()[k].clone()),
        }
    }

    fn to_lean(&self) -> DelimiterMatchState {
        DelimiterMatchState::mk(
            LArray::from_vec(self.delimiters.iter().map(|f| f.to_lean()).collect()),
            LArray::from_vec(self.output.clone()),
            LArray::from_vec(
                self.math_openers
                    .iter()
                    .map(|(p, len, idx)| Prod::new(pos_at(*p), Prod::new(len.clone(), idx.clone())))
                    .collect(),
            ),
            Vector::mk(LArray::from_vec(self.openers_bottom.to_vec())),
        )
    }

    /// `delimiters.back!`: the top of the stack, or the default frame and `back!`'s panic.
    fn top(&self) -> Frame {
        match self.delimiters.last() {
            Some(f) => f.clone(),
            None => {
                lean_obj::lean_h::panic_fn_borrowed(
                    &Frame::default().to_lean().into_obj(),
                    lean_obj::LString::new("Error: index out of bounds"),
                );
                Frame::default()
            }
        }
    }
}

/// The text inline of `[a, b)`.
pub fn text_inline((a, b): (usize, usize)) -> Inline {
    Inline::text(Subslice::mk(pos_at(a), pos_at(b)))
}

/// The bounds of a `.text` inline.
fn text_bounds(i: &Inline) -> Option<(usize, usize)> {
    match i.view() {
        InlineView::Text { range } => Some((
            pos_offset(range.start_inclusive()),
            pos_offset(range.end_exclusive()),
        )),
        _ => None,
    }
}

/// `coalesceText inlines`: each text inline that begins where the text inline before it ends
/// merged into it.
fn coalesce_text(s: &Slice, inlines: &[Inline]) -> Vec<Inline> {
    let mut acc: Vec<Inline> = Vec::with_capacity(inlines.len());
    for inl in inlines {
        if let (Some((a, b)), Some((a0, b0))) = (text_bounds(inl), acc.last().and_then(text_bounds))
            && b0 == a
        {
            acc.pop();
            acc.push(Inline::text(subslice_clamped(s, pos_at(a0), pos_at(b))));
            continue;
        }
        acc.push(inl.clone());
    }
    acc
}

/// `bottomKey seq`: the kind of a closer, from its character, its original length modulo 3 and
/// whether it can also open.
fn bottom_key(seq: &Seq) -> usize {
    (if seq.ch == '*' { 0 } else { 6 }) + mod3(&seq.orig_len) * 2 + usize::from(seq.can_open)
}

/// `findMatchingOpener stack seq bottom`: the index of the topmost opener above `bottom` that
/// the closer `seq` can match, honoring the rule about lengths that are a multiple of 3.
fn find_matching_opener(stack: &[Frame], seq: &Seq, bottom: &Nat) -> Option<usize> {
    let mut i = stack.len();
    let bottom = bottom.cut();
    while bottom < i {
        i -= 1;
        let opener = &stack[i];
        if opener.ch == seq.ch {
            let (opened, closing) = (mod3(&opener.orig_len), mod3(&seq.orig_len));
            let both_can_both = opener.can_close || seq.can_open;
            let blocked =
                both_can_both && (opened + closing) % 3 == 0 && (opened != 0 || closing != 0);
            if !blocked {
                return Some(i);
            }
        }
    }
    None
}

impl DState {
    /// `emit inl`.
    fn emit(&mut self, inl: Inline) {
        self.output.push(inl);
    }

    /// `openDelimiter ch startPos origLen remaining canClose`: an opener pushed on the stack, its
    /// characters a text inline of the output; the bounds above the stack lowered to its size.
    fn open_delimiter(
        &mut self,
        b: &[u8],
        ch: char,
        start: usize,
        orig_len: Nat,
        remaining: Nat,
        can_close: bool,
    ) {
        let size = self.delimiters.len();
        let out_idx = Nat::small(self.output.len());
        self.output
            .push(text_inline(delimiter_bounds(b, start, &remaining)));
        self.delimiters.push(Frame {
            ch,
            start,
            orig_len,
            remaining,
            can_close,
            out_idx,
        });
        self.lower_bottoms(size);
    }

    /// The bounds above `size` lowered to it: `openersBottom.map (min · size)`.
    fn lower_bottoms(&mut self, size: usize) {
        let size = Nat::small(size);
        for b in &mut self.openers_bottom {
            if *b > size {
                *b = size.clone();
            }
        }
    }

    /// `abandonOpener`: the topmost opener popped, its characters left in the output as text.
    fn abandon_opener(&mut self) {
        self.delimiters.pop();
    }

    /// `closeMatched matchLen openDelim closeDelim`: the output after the topmost opener wrapped
    /// as `.bold` (`matchLen == 2`) or `.italic`, the opener dropped or its text shrunk to the
    /// characters that remain; the math openers inside the span discarded.
    fn close_matched(
        &mut self,
        s: &Slice,
        match_len: &Nat,
        open_delim: Subslice,
        close_delim: Subslice,
    ) {
        let opener = self.top();
        let new_rem = opener.remaining.sub(match_len);
        let out_idx = opener.out_idx.cut();
        let from = (out_idx + 1).min(self.output.len());
        let out_idx = out_idx.min(self.output.len());
        let content = LArray::from_vec(coalesce_text(s, &self.output[from..]));
        let wrapped = if *match_len == Nat::small(2) {
            Inline::bold(open_delim, content, close_delim)
        } else {
            Inline::italic(open_delim, content, close_delim)
        };
        self.math_openers
            .retain(|(_, _, out_idx)| *out_idx <= opener.out_idx);
        self.delimiters.pop();
        if new_rem.is_zero() {
            self.output.truncate(out_idx);
            self.output.push(wrapped);
        } else {
            self.output.truncate(from);
            // `set!` at the opener's index: out of bounds, the output is unchanged.
            if let Some(slot) = self.output.get_mut(out_idx) {
                *slot = text_inline(delimiter_bounds(slice_bytes(s), opener.start, &new_rem));
            } else {
                lean_obj::lean_h::panic_fn_borrowed(
                    &LArray::from_vec(self.output.clone()).into_obj(),
                    lean_obj::LString::new("Error: index out of bounds"),
                );
            }
            self.output.push(wrapped);
            self.delimiters.push(Frame {
                remaining: new_rem,
                ..opener
            });
        }
    }

    /// `finalizeEmphasis`: every opener still on the stack abandoned; the final inlines.
    fn finalize(&mut self, s: &Slice) -> Vec<Inline> {
        self.delimiters.clear();
        coalesce_text(s, &self.output)
    }

    /// `processDelimSequence seq`: `seq` as a closer, matched repeatedly against compatible
    /// openers (abandoning the unmatched openers above each); its remaining characters an opener
    /// when it can open, else text.
    fn process_delim_sequence(&mut self, s: &Slice, seq: Seq) {
        let b = slice_bytes(s);
        let two = Nat::small(2);
        let mut seq_rem = seq.orig_len.clone();
        let mut seq_start = seq.start;
        if seq.can_close {
            let key = bottom_key(&seq);
            while !seq_rem.is_zero() {
                match find_matching_opener(&self.delimiters, &seq, &self.openers_bottom[key]) {
                    None => {
                        // No opener on the stack can match this kind of closer: later searches
                        // for the same kind start above the current stack.
                        self.openers_bottom[key] = Nat::small(self.delimiters.len());
                        break;
                    }
                    Some(idx) => {
                        while self.delimiters.len() > idx + 1 {
                            self.abandon_opener();
                        }
                        let opener = self.top();
                        let match_len = if opener.remaining >= two && seq_rem >= two {
                            two.clone()
                        } else {
                            Nat::small(1)
                        };
                        let open_at = nextn(b, opener.start, &opener.remaining.sub(&match_len));
                        let (oa, ob) = delimiter_bounds(b, open_at, &match_len);
                        let (ca, cb) = delimiter_bounds(b, seq_start, &match_len);
                        self.close_matched(
                            s,
                            &match_len,
                            Subslice::mk(pos_at(oa), pos_at(ob)),
                            Subslice::mk(pos_at(ca), pos_at(cb)),
                        );
                        seq_rem = seq_rem.sub(&match_len);
                        seq_start = nextn(b, seq_start, &match_len);
                    }
                }
            }
        }
        if !seq_rem.is_zero() {
            if seq.can_open {
                self.open_delimiter(b, seq.ch, seq_start, seq.orig_len, seq_rem, seq.can_close);
            } else {
                self.emit(text_inline(delimiter_bounds(b, seq_start, &seq_rem)));
            }
        }
    }

    /// `processMathSequence seq`: a `$` sequence that can close matches the most recent pending
    /// opener of the same length, the output since it becoming the math's content (verbatim
    /// source), and every pending opener is discarded; one that can open becomes a pending
    /// opener; any other is text.
    fn process_math_sequence(&mut self, src: &Src, seq: Seq) {
        let dollars = delimiter_bounds(src.b, seq.start, &seq.orig_len);
        if seq.can_close
            && let Some((open_start, open_len, out_idx)) = self.math_openers.last().cloned()
            && open_len == seq.orig_len
        {
            let open_dollars = delimiter_bounds(src.b, open_start, &open_len);
            let content = src.lines_between(nextn(src.b, open_start, &open_len), seq.start);
            let math = Inline::math(
                src.subslice(open_dollars.0, open_dollars.1),
                lean_types::lean::data::markdown::inline::MathContent::mk(content),
                src.subslice(dollars.0, dollars.1),
                seq.orig_len == Nat::small(2),
            );
            self.delimiters.retain(|f| f.out_idx < out_idx);
            self.output.truncate(out_idx.cut().min(self.output.len()));
            self.output.push(math);
            self.lower_bottoms(self.delimiters.len());
            self.math_openers.clear();
            return;
        }
        if seq.can_open {
            let out_idx = Nat::small(self.output.len());
            self.output.push(text_inline(dollars));
            self.math_openers.push((seq.start, seq.orig_len, out_idx));
        } else {
            self.emit(text_inline(dollars));
        }
    }
}

/// `processEmphasis ctx toks`: the delimiter sequences of `toks` matched (CommonMark §6.2, with
/// the rule about lengths that are a multiple of 3, and the LaTeX math extension), giving the
/// final flat inline array; unmatched delimiters are text.
pub fn process_emphasis_toks(src: &Src, toks: &[Tok]) -> Vec<Inline> {
    let mut st = DState::empty();
    for tok in toks {
        match tok {
            Tok::Inline(inl) => st.emit(inl.clone()),
            Tok::Delim(seq) if seq.ch == '$' => st.process_math_sequence(src, seq.clone()),
            Tok::Delim(seq) => st.process_delim_sequence(src.s, seq.clone()),
        }
    }
    st.finalize(src.s)
}

/// `processEmphasis ctx toks`.
#[lean_obj::lean_export("Lean.Markdown.processEmphasis", boxed)]
pub fn process_emphasis(
    s: &Slice,
    ctx: &InlineContext,
    toks: &LArray<InlineTok>,
) -> LArray<Inline> {
    let src = Src::new(s, ctx.src());
    LArray::from_vec(process_emphasis_toks(&src, &toks_of(toks)))
}

/// `pushTokText out textStart pos`.
#[lean_obj::lean_export("Lean.Markdown.pushTokText", boxed, red_arg(x1, x2, x3))]
pub fn push_tok_text_export(
    _s: &Slice,
    out: LArray<InlineTok>,
    text_start: SlicePos,
    pos: SlicePos,
) -> LArray<InlineTok> {
    if pos_offset(&text_start) < pos_offset(&pos) {
        out.push(InlineTok::inline(Inline::text(Subslice::mk(
            text_start, pos,
        ))))
    } else {
        out
    }
}

/// `delimiterSubslice p n`: the subslice of the `n` delimiter characters at `p`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.delimiterSubslice",
    boxed
)]
pub fn delimiter_subslice(s: &Slice, p: SlicePos, n: Nat) -> Subslice {
    let b = slice_bytes(s);
    let end = nextn(b, pos_offset(&p), &n);
    Subslice::mk(p, pos_at(end))
}

/// `bottomKey seq`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.bottomKey",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn bottom_key_export(_s: &Slice, seq: &DelimSequence) -> Nat {
    Nat::small(bottom_key(&Seq::of(seq)))
}

/// `DelimiterMatchState.empty`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.DelimiterMatchState.empty",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn delimiter_match_state_empty(_s: &Slice) -> DelimiterMatchState {
    DState::empty().to_lean()
}

/// `coalesceText inlines`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.coalesceText",
    boxed
)]
pub fn coalesce_text_export(s: &Slice, inlines: &LArray<Inline>) -> LArray<Inline> {
    LArray::from_vec(coalesce_text(s, inlines.as_slice()))
}

/// A `DelimM` result: the value and the state.
fn delim_m<T: Value>(v: T, st: &DState) -> Prod<T, DelimiterMatchState> {
    Prod::new(v, st.to_lean())
}

/// `()`.
fn unit() -> Obj {
    Obj::boxed(0)
}

/// `emit inl`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.emit",
    boxed,
    red_arg(x1, x3)
)]
pub fn emit_export(
    _s: &Slice,
    inl: Inline,
    _ctx: &InlineContext,
    st: DelimiterMatchState,
) -> Prod<Obj, DelimiterMatchState> {
    let mut d = DState::of(&st);
    d.emit(inl);
    delim_m(unit(), &d)
}

/// `openDelimiter ch startPos origLen remaining canClose`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.openDelimiter",
    boxed,
    red_arg(x0 borrowed, x1, x2, x3, x4, x5, x7),
    red_arg_boxed
)]
#[allow(clippy::too_many_arguments)]
pub fn open_delimiter_export(
    s: &Slice,
    ch: char,
    start_pos: SlicePos,
    orig_len: Nat,
    remaining: Nat,
    can_close: bool,
    _ctx: &InlineContext,
    st: DelimiterMatchState,
) -> Prod<Obj, DelimiterMatchState> {
    let mut d = DState::of(&st);
    d.open_delimiter(
        slice_bytes(s),
        ch,
        pos_offset(&start_pos),
        orig_len,
        remaining,
        can_close,
    );
    delim_m(unit(), &d)
}

/// `abandonOpener`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.abandonOpener",
    boxed,
    red_arg(x2)
)]
pub fn abandon_opener_export(
    _s: &Slice,
    _ctx: &InlineContext,
    st: DelimiterMatchState,
) -> Prod<Obj, DelimiterMatchState> {
    let mut d = DState::of(&st);
    d.abandon_opener();
    delim_m(unit(), &d)
}

/// `closeMatched matchLen openDelim closeDelim`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.closeMatched",
    boxed,
    red_arg(x0 borrowed, x1 borrowed, x2, x3, x5),
    red_arg_boxed
)]
pub fn close_matched_export(
    s: &Slice,
    match_len: &Nat,
    open_delim: Subslice,
    close_delim: Subslice,
    _ctx: &InlineContext,
    st: DelimiterMatchState,
) -> Prod<Obj, DelimiterMatchState> {
    let mut d = DState::of(&st);
    d.close_matched(s, match_len, open_delim, close_delim);
    delim_m(unit(), &d)
}

/// `finalizeEmphasis`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.finalizeEmphasis",
    boxed,
    red_arg(x0 borrowed, x2),
    red_arg_boxed
)]
pub fn finalize_emphasis_export(
    s: &Slice,
    _ctx: &InlineContext,
    st: DelimiterMatchState,
) -> Prod<LArray<Inline>, DelimiterMatchState> {
    let mut d = DState::of(&st);
    let out = d.finalize(s);
    delim_m(LArray::from_vec(out), &d)
}

/// `findMatchingOpener stack seq bottom`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.findMatchingOpener",
    boxed,
    red_arg(x1 borrowed, x2 borrowed, x3 borrowed),
    red_arg_boxed
)]
pub fn find_matching_opener_export(
    _s: &Slice,
    stack: &LArray<OpenerFrame>,
    seq: &DelimSequence,
    bottom: &Nat,
) -> LOption<Nat> {
    let stack: Vec<Frame> = stack.iter().map(Frame::of).collect();
    LOption::from_option(find_matching_opener(&stack, &Seq::of(seq), bottom).map(Nat::small))
}

/// `processDelimSequence seq`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.processDelimSequence",
    boxed
)]
pub fn process_delim_sequence_export(
    s: &Slice,
    seq: DelimSequence,
    _ctx: &InlineContext,
    st: DelimiterMatchState,
) -> Prod<Obj, DelimiterMatchState> {
    let mut d = DState::of(&st);
    d.process_delim_sequence(s, Seq::of(&seq));
    delim_m(unit(), &d)
}

/// `processMathSequence seq`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.processMathSequence",
    boxed
)]
pub fn process_math_sequence_export(
    s: &Slice,
    seq: DelimSequence,
    ctx: &InlineContext,
    st: DelimiterMatchState,
) -> Prod<Obj, DelimiterMatchState> {
    let src = Src::new(s, ctx.src());
    let mut d = DState::of(&st);
    d.process_math_sequence(&src, Seq::of(&seq));
    delim_m(unit(), &d)
}

/// `instInhabitedInlineTok.default`: the default inline.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInlineTok.default", boxed)]
pub fn inst_inhabited_inline_tok_default(s: &Slice) -> InlineTok {
    InlineTok::inline(crate::data::data::markdown::inline::inst_inhabited_inline_default(s))
}

/// `instInhabitedInlineTok`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInlineTok", boxed)]
pub fn inst_inhabited_inline_tok(s: &Slice) -> Inhabited<InlineTok> {
    Inhabited::mk(inst_inhabited_inline_tok_default(s))
}

/// `instInhabitedOpenerFrame.default`.
#[lean_obj::lean_export(
    "Lean.Markdown.instInhabitedOpenerFrame.default",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_inhabited_opener_frame_default(_s: &Slice) -> OpenerFrame {
    Frame::default().to_lean()
}

/// `instInhabitedOpenerFrame`: its default.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.instInhabitedOpenerFrame",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_inhabited_opener_frame(s: &Slice) -> Inhabited<OpenerFrame> {
    Inhabited::mk(inst_inhabited_opener_frame_default(s))
}

/// `InlineTok.ctorIdx`: the index of the token's constructor.
#[lean_obj::lean_export(
    "Lean.Markdown.InlineTok.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn inline_tok_ctor_idx_impl(_s: &Slice, x: &InlineTok) -> Nat {
    Nat::small(usize::from(x.as_obj().tag().unwrap_or(0)))
}
