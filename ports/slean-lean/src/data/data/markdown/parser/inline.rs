//! Lean/Data/Markdown/Parser/Inline.lean (Lean v4.37.0, Apache 2.0).
//!
//! Pass 2, the inline parser: the inline elements of a block's text. The tokenizer reads the
//! inline source and recognizes each non-emphasis inline in turn (backslash escapes §2.4,
//! character references §2.5, inline code §6.1, links §6.3, images §6.4, autolinks §6.5, raw HTML
//! §6.6, hard and soft line breaks §6.7–6.8), keeping the `*`/`_` (and `$`) delimiter sequences for
//! emphasis matching (§6.2, `Parser.Emphasis`). Links and images follow the bracket stack procedure
//! of the specification's appendix.
//!
//! The tokenizer runs on [`TState`], the `InlineTokenizerState` as Rust values, in a [`Ctx`]; the
//! exports of the module's `TokenizeM` and `LinkTargetM` functions convert at their boundary.

use crate::data::data::markdown::inline::normalize_label;
use crate::data::data::markdown::inline_cursor::{Cur, Src};
use crate::data::data::markdown::lines::{pos_at, pos_offset, slice_bytes};
use crate::data::data::markdown::parser::emphasis::{
    Seq, Tok, process_emphasis_toks, push_tok_text, toks_to_lean,
};
use crate::data::data::markdown::parser::html::{
    Memo, parse_closing_tag, parse_markup_declaration, parse_open_tag, parse_processing_instruction,
};
use crate::data::data::markdown::parser::link_syntax::{parse_link_destination, parse_link_title};
use crate::data::data::markdown::parser::ref_def::parse_link_label;
use crate::data::data::markdown::text::{
    decode_character_reference, is_ascii_control, is_ascii_punctuation,
};
use crate::data::data::markdown::unicode::character_classes::{
    is_unicode_punctuation, is_unicode_whitespace,
};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::markdown::inline::InlineApi;
use lean_types::lean::data::markdown::inline::InlineCodeContentApi;
use lean_types::lean::data::markdown::inline::LinkTargetApi;
use lean_types::lean::data::markdown::inline::ReferenceLinkFormApi;
use lean_types::lean::data::markdown::inline::{
    Inline, InlineCodeContent, LinkDestination, LinkLabel, LinkTarget, LinkTitle, RefTarget,
    ReferenceLinkForm,
};
use lean_types::lean::data::markdown::inline_cursor::InlineContextApi;
use lean_types::lean::data::markdown::inline_cursor::InlineCursorApi;
use lean_types::lean::data::markdown::inline_cursor::{InlineContext, InlineCursor};
use lean_types::lean::data::markdown::inline_source::InlineSource;
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::lean::data::markdown::parser::emphasis::InlineTok;
use lean_types::lean::data::markdown::parser::html::HtmlScanMemo;
use lean_types::lean::data::markdown::parser::inline::BracketOpenerApi;
use lean_types::lean::data::markdown::parser::inline::InlineTokenizerStateApi;
use lean_types::lean::data::markdown::parser::inline::{BracketOpener, InlineTokenizerState};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_init::core_data::init::data::char::basic::char_is_whitespace;
use slean_rt::containers::HashMapExt;

type LOption<T> = lean_types::Option<T>;

/// The inline parser's context (`InlineContext`): the document's reference definitions, the
/// source being parsed, and whether the `latexMath` extension is enabled.
struct Ctx<'a> {
    src: Src<'a>,
    refs: &'a HashMap<LinkLabel, RefTarget>,
    latex_math: bool,
}

impl<'a> Ctx<'a> {
    fn of(s: &'a Slice, ctx: &'a InlineContext) -> Ctx<'a> {
        Ctx {
            src: Src::new(s, ctx.src()),
            refs: HashMap::cast_ref(ctx.refs()),
            latex_math: ctx.extensions(),
        }
    }
}

/// `countSequence cur c`: the number of `c`s at the start of `cur` and the position after them.
fn count_sequence(src: &Src, cur: Cur, c: char) -> (usize, usize) {
    let (after, n) = cur.take_sequence(src, c);
    (n, after.start)
}

/// `parseCharacterReference? cur`: the character reference at `cur` (at its `&`) as an
/// `Inline.entity`, and the position past its `;`.
fn parse_character_reference(src: &Src, cur: Cur) -> Option<(Inline, usize)> {
    let start = cur.start;
    let (value, after) = decode_character_reference(src.s, &pos_at(cur.drop1(src).start))?;
    Some((Inline::entity(src.clamped(start, after), value), after))
}

/// `isEmailLocalChar c`: ASCII alphanumerics and ``.!#$%&'*+/=?^_`{|}~-`` (CommonMark §6.5).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.isEmailLocalChar",
    boxed
)]
pub fn email_local_char(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(
            c,
            '.' | '!'
                | '#'
                | '$'
                | '%'
                | '&'
                | '\''
                | '*'
                | '+'
                | '/'
                | '='
                | '?'
                | '^'
                | '_'
                | '`'
                | '{'
                | '|'
                | '}'
                | '~'
                | '-'
        )
}

/// `parseAutolinkUri? cur`: a URI autolink just after its `<`; the position of its `>`.
fn parse_autolink_uri(src: &Src, cur: Cur) -> Option<usize> {
    if !cur.front_q(src).is_some_and(|c| c.is_ascii_alphabetic()) {
        return None;
    }
    let mut rest = cur.drop1(src);
    let mut scheme_len = 1;
    while !rest.is_empty() && scheme_len < 32 {
        let c = rest.front(src);
        if c.is_ascii_alphanumeric() || c == '+' || c == '-' || c == '.' {
            scheme_len += 1;
            rest = rest.drop1(src);
        } else {
            break;
        }
    }
    if scheme_len < 2 || rest.front_q(src) != Some(':') {
        return None;
    }
    rest = rest.drop1(src);
    while !rest.is_empty() {
        let c = rest.front(src);
        if c == '>' {
            return Some(rest.start);
        }
        if c == '<' || char_is_whitespace(c) || is_ascii_control(c) {
            return None;
        }
        rest = rest.drop1(src);
    }
    None
}

/// `parseAutolinkEmail? cur`: an email autolink just after its `<`, following CommonMark §6.5's
/// HTML5-style email regex; the position of its `>`.
fn parse_autolink_email(src: &Src, cur: Cur) -> Option<usize> {
    let mut rest = cur;
    let mut local_len = 0;
    while rest.front_q(src).is_some_and(email_local_char) {
        local_len += 1;
        rest = rest.drop1(src);
    }
    if local_len == 0 || rest.front_q(src) != Some('@') {
        return None;
    }
    rest = rest.drop1(src);
    // The domain has at least one label.
    while !rest.is_empty() {
        let first = rest.front(src);
        if !first.is_ascii_alphanumeric() {
            return None;
        }
        rest = rest.drop1(src);
        let mut label_len = 1;
        let mut last = first;
        while label_len < 63 {
            let Some(c) = rest.front_q(src) else { break };
            if c.is_ascii_alphanumeric() || c == '-' {
                label_len += 1;
                last = c;
                rest = rest.drop1(src);
            } else {
                break;
            }
        }
        // A label cannot end with a hyphen.
        if last == '-' {
            return None;
        }
        match rest.front_q(src)? {
            '>' => return Some(rest.start),
            '.' => rest = rest.drop1(src),
            _ => return None,
        }
    }
    None
}

/// `parseAutolink? cur`: the autolink at `cur` (at its `<`) as an `Inline.autolink`, and the
/// position past its `>`.
fn parse_autolink(src: &Src, cur: Cur) -> Option<(Inline, usize)> {
    let (oa, ob) = cur.char_subslice_q(src)?;
    if cur.front_q(src) != Some('<') {
        return None;
    }
    let after_open = cur.drop1(src);
    let inner = after_open.start;
    let (is_link, close_pos) = match parse_autolink_uri(src, after_open) {
        Some(p) => (true, p),
        None => (false, parse_autolink_email(src, after_open)?),
    };
    let close_rest = src.cursor(close_pos, cur.stop);
    let (ca, cb) = close_rest.char_subslice_q(src)?;
    let autolink = Inline::autolink(
        src.subslice(oa, ob),
        src.clamped(inner, close_pos),
        src.subslice(ca, cb),
        !is_link,
    );
    Some((autolink, cb))
}

/// `parseRawHtml? cur`: the raw HTML at `cur` (at its `<`) as an `Inline.html`, and the position
/// after its closing `>`.
fn parse_raw_html(src: &Src, cur: Cur, memo: &mut Memo) -> Option<(Inline, usize)> {
    if cur.front_q(src) != Some('<') {
        return None;
    }
    let after_open = cur.drop1(src);
    let after = match after_open.front_q(src)? {
        '/' => parse_closing_tag(src, after_open.drop1(src))?,
        '?' => parse_processing_instruction(src, after_open.drop1(src), memo)?,
        '!' => parse_markup_declaration(src, after_open.drop1(src), memo)?,
        c if c.is_ascii_alphabetic() => parse_open_tag(src, after_open)?,
        _ => return None,
    };
    let html = Inline::html(src.lines_between(cur.start, after.start));
    Some((html, after.start))
}

/// `skipInlineWs cur`: the position after the spaces, tabs and line endings at `cur`.
fn skip_inline_ws(src: &Src, cur: Cur) -> usize {
    let mut cur = cur;
    while cur.front_q(src).is_some_and(char_is_whitespace) {
        cur = cur.drop1(src);
    }
    cur.start
}

/// `parseInlineLinkTarget? cur`: the body of an inline link target, just after its `(`: the
/// destination, the title (after whitespace), and the position of the `)`.
fn parse_inline_link_target(
    src: &Src,
    cur: Cur,
) -> Option<(LinkDestination, Option<LinkTitle>, usize)> {
    let stop = cur.stop;
    let (destination, after_url) =
        parse_link_destination(src, src.cursor(skip_inline_ws(src, cur), stop))?;
    let after_url_ws = skip_inline_ws(src, after_url);
    let mut title = None;
    let mut after_title = after_url_ws;
    // A title must be separated from the destination by whitespace (CommonMark §6.3).
    if after_url_ws != after_url.start
        && let Some((t, after_closer)) = parse_link_title(src, src.cursor(after_url_ws, stop))
    {
        title = Some(t);
        after_title = skip_inline_ws(src, after_closer);
    }
    if src.cursor(after_title, stop).front_q(src) != Some(')') {
        return None;
    }
    Some((destination, title, after_title))
}

/// `classifyDelim ch prevChar nextChar`: whether a `*`/`_` sequence between `prevChar` and
/// `nextChar` can open and can close emphasis (the flanking rules, CommonMark §6.2).
fn classify_delim(ch: char, prev: char, next: char) -> (bool, bool) {
    let before_ws = is_unicode_whitespace(prev);
    let after_ws = is_unicode_whitespace(next);
    let before_punct = is_unicode_punctuation(prev);
    let after_punct = is_unicode_punctuation(next);
    let left_flanking = !after_ws && (!after_punct || before_ws || before_punct);
    let right_flanking = !before_ws && (!before_punct || after_ws || after_punct);
    let can_open = if ch == '*' {
        left_flanking
    } else {
        left_flanking && (!right_flanking || before_punct)
    };
    let can_close = if ch == '*' {
        right_flanking
    } else {
        right_flanking && (!left_flanking || after_punct)
    };
    (can_open, can_close)
}

/// `linkRef label`: the reference target `label` refers to.
fn link_ref(ctx: &Ctx, label: &Lines) -> Option<RefTarget> {
    ctx.refs.get(&normalize_label(ctx.src.s, label)).cloned()
}

/// `parseLinkSuffix?.interiorLabel?`: the lines of the bracket interior, if it is a link label
/// that stops at this bracket's `]`.
fn interior_label(
    ctx: &Ctx,
    open_bracket: (usize, usize),
    close_bracket: (usize, usize),
) -> Option<Lines> {
    let src = &ctx.src;
    let interior = src.cursor(open_bracket.1, close_bracket.1);
    let (label, at_close) = parse_link_label(src, interior)?;
    (at_close.start == close_bracket.0).then_some(label)
}

/// `parseLinkSuffix?.shortcutForm`: the `[…]` form, the bracket interior itself the label.
fn shortcut_form(
    ctx: &Ctx,
    open_bracket: (usize, usize),
    close_bracket: (usize, usize),
    after_close: usize,
) -> Option<(LinkTarget, usize)> {
    if ctx.refs.is_empty() {
        return None;
    }
    let label = interior_label(ctx, open_bracket, close_bracket)?;
    let target = link_ref(ctx, &label)?;
    Some((
        LinkTarget::reference(target, label, ReferenceLinkForm::shortcut()),
        after_close,
    ))
}

/// `parseLinkSuffix?.inlineForm`: the `(url)` / `(url "title")` form. Of `after_close_rest` it asks its character alone, which is the
/// text's, whatever lines the cursor is in.
fn inline_form(ctx: &Ctx, after_close_rest: Cur) -> Option<(LinkTarget, usize)> {
    let src = &ctx.src;
    let (pa, pb) = after_close_rest.char_subslice_q(src)?;
    let (destination, title, paren_end) =
        parse_inline_link_target(src, src.cursor(pb, src.stop_pos()))?;
    let (ca, cb) = src.cursor(paren_end, src.stop_pos()).char_subslice_q(src)?;
    let target = LinkTarget::inline(
        src.subslice(pa, pb),
        destination,
        src.subslice(ca, cb),
        LOption::from_option(title),
    );
    Some((target, cb))
}

/// `parseLinkSuffix?.referenceForm`: the full `[label]` and collapsed `[]` forms after the link
/// text, `after_close_rest` at the `[`. A link label or `[]` commits to the reference form (an
/// unresolved label fails); a `[` that does not begin a label leaves the shortcut form. `here`: the source that `after_close_rest` is in,
/// whose lines the label has.
fn reference_form(
    ctx: &Ctx,
    here: &Src,
    open_bracket: (usize, usize),
    close_bracket: (usize, usize),
    after_close: usize,
    after_close_rest: Cur,
) -> Option<(LinkTarget, usize)> {
    // Without definitions, a label can never resolve.
    if ctx.refs.is_empty() {
        return None;
    }
    let (la, lb) = after_close_rest.char_subslice_q(here)?;
    let after_open = after_close_rest.drop1(here);
    if after_open.front_q(here) == Some(']') {
        // In the collapsed form, the link text serves as the label.
        let (ca, cb) = after_open.char_subslice_q(here)?;
        let label = interior_label(ctx, open_bracket, close_bracket)?;
        let target = link_ref(ctx, &label)?;
        let form = ReferenceLinkForm::collapsed(here.subslice(la, lb), here.subslice(ca, cb));
        Some((LinkTarget::reference(target, label, form), cb))
    } else {
        match parse_link_label(here, after_open) {
            None => shortcut_form(ctx, open_bracket, close_bracket, after_close),
            Some((label, at_close)) => {
                let (ca, cb) = at_close.char_subslice_q(here)?;
                let target = link_ref(ctx, &label)?;
                let form = ReferenceLinkForm::full(here.subslice(la, lb), here.subslice(ca, cb));
                Some((LinkTarget::reference(target, label, form), cb))
            }
        }
    }
}

/// `parseLinkSuffix? openBracket closeBracket afterClose`: the target of a `[…]` link or `![…]`
/// image after its `]` (inline, full, collapsed or shortcut form) and the position after it.
fn parse_link_suffix(
    ctx: &Ctx,
    open_bracket: (usize, usize),
    close_bracket: (usize, usize),
    after_close: usize,
) -> Option<(LinkTarget, usize)> {
    let src = &ctx.src;
    let after_close_rest = src.cursor(after_close, src.stop_pos());
    match after_close_rest.front_q(src) {
        // The inline form takes precedence; on failure, the shortcut form.
        Some('(') => inline_form(ctx, after_close_rest)
            .or_else(|| shortcut_form(ctx, open_bracket, close_bracket, after_close)),
        Some('[') => reference_form(
            ctx,
            src,
            open_bracket,
            close_bracket,
            after_close,
            after_close_rest,
        ),
        _ => shortcut_form(ctx, open_bracket, close_bracket, after_close),
    }
}

/// A `BracketOpener`: a `[` or `![` that may begin a link or image; its text token is at
/// `tok_idx` of the output, the link's text the tokens after it.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Bracket {
    tok_idx: Nat,
    bang: Option<(usize, usize)>,
    open: (usize, usize),
    active: bool,
}

/// The bounds of a subslice.
fn bounds(sl: &Subslice) -> (usize, usize) {
    (
        pos_offset(sl.start_inclusive()),
        pos_offset(sl.end_exclusive()),
    )
}

/// The subslice of bounds `(a, b)`.
fn subslice((a, b): (usize, usize)) -> Subslice {
    Subslice::mk(pos_at(a), pos_at(b))
}

impl Bracket {
    fn of(b: &BracketOpener) -> Bracket {
        Bracket {
            tok_idx: b.tok_idx().clone(),
            bang: b.bang_q().get().map(bounds),
            open: bounds(b.open_bracket()),
            active: b.active(),
        }
    }

    fn to_lean(&self) -> BracketOpener {
        BracketOpener::mk(
            self.tok_idx.clone(),
            LOption::from_option(self.bang.map(subslice)),
            subslice(self.open),
            self.active,
        )
    }
}

/// `closeBracket.deactivateFrom brackets i`: the `[` openers below index `i` deactivated, from the
/// highest down, stopping at the first that is already inactive.
fn deactivate_from(brackets: &mut [Bracket], i: usize) {
    let below = i.min(brackets.len());
    for b in brackets[..below].iter_mut().rev() {
        if b.bang.is_some() {
            continue;
        }
        if !b.active {
            return;
        }
        b.active = false;
    }
}

/// The `InlineTokenizerState`: the tokens emitted so far, the unconsumed input, the start of the
/// pending plain text, the character before the input (for the flanking rules), the bracket
/// openers (innermost last), and the memos of the searches for backtick sequences and HTML
/// closers that reached the end of the input.
///
/// The input is a cursor into a source of its own, `rest_src`. What steps on from it goes by that source's lines; the input behind a
/// finished inline is a cursor into the context's (`src.cursor after stop`). The parser gives both the same one, a program that makes a
/// state itself needn't.
struct TState {
    out: Vec<Tok>,
    rest: Cur,
    rest_src: InlineSource,
    rest_line: Nat,
    text_start: usize,
    prev_char: char,
    brackets: Vec<Bracket>,
    last_backtick_sequence: HashMap<Nat, SlicePos>,
    backticks_scanned: bool,
    html_scans: Memo,
}

/// `subsliceClamped a b`: the subslice from `a` to `b`, or the empty one at `a`.
fn clamped(a: usize, b: usize) -> Subslice {
    subslice((a, b.max(a)))
}

impl TState {
    /// `InlineTokenizerState.init src`.
    fn init(src: &Src) -> TState {
        TState {
            out: Vec::new(),
            rest: src.cursor(src.start_pos(), src.stop_pos()),
            rest_src: src.src.clone(),
            rest_line: Nat::small(0),
            text_start: src.start_pos(),
            prev_char: ' ',
            brackets: Vec::new(),
            last_backtick_sequence: HashMap::empty(),
            backticks_scanned: false,
            html_scans: Memo::default(),
        }
    }

    fn of(st: &InlineTokenizerState) -> TState {
        let mut t = TState {
            out: crate::data::data::markdown::parser::emphasis::toks_of(st.out()),
            rest: Cur::of(st.rest()),
            rest_src: st.rest().source().clone(),
            rest_line: Nat::small(0),
            text_start: pos_offset(st.text_start()),
            prev_char: char::from_u32(st.prev_char()).unwrap_or('A'),
            brackets: st.brackets().iter().map(Bracket::of).collect(),
            last_backtick_sequence: st.last_backtick_sequence().clone(),
            backticks_scanned: st.backticks_scanned(),
            html_scans: Memo::of(st.html_scans()),
        };
        t.set_rest(st.rest());
        t
    }

    /// The unconsumed input, the Lean cursor `c`.
    fn set_rest(&mut self, c: &InlineCursor) {
        self.rest = Cur::of(c);
        self.rest_src = c.source().clone();
        self.rest_line = c.line().clone();
    }

    fn to_lean(&self) -> InlineTokenizerState {
        let line = if self.rest.line == usize::MAX {
            self.rest_line.clone()
        } else {
            Nat::small(self.rest.line)
        };
        let rest = InlineCursor::mk(
            self.rest_src.clone(),
            line,
            pos_at(self.rest.start),
            pos_at(self.rest.stop),
        );
        InlineTokenizerState::mk(
            toks_to_lean(&self.out),
            rest,
            pos_at(self.text_start),
            self.prev_char as u32,
            LArray::from_vec(self.brackets.iter().map(|b| b.to_lean()).collect()),
            self.last_backtick_sequence.clone(),
            self.backticks_scanned,
            self.html_scans.to_lean(),
        )
    }

    /// Whether the input is a cursor into the source `src` itself.
    fn is_in(&self, src: &Src) -> bool {
        self.rest_src.as_obj().ptr_eq(src.src.as_obj())
    }

    /// The input is a cursor into the source `src` from now on.
    fn goes_on_in(&mut self, src: &Src) {
        if !self.is_in(src) {
            self.rest_src = src.src.clone();
        }
    }

    /// `recognize tok matchStart resumeRest newPrev`: the pending text before `matchStart` and
    /// `tok` emitted, the input resumed at `resume_rest`.
    fn recognize(&mut self, tok: Tok, match_start: usize, resume_rest: Cur, new_prev: char) {
        push_tok_text(&mut self.out, self.text_start, match_start);
        self.out.push(tok);
        self.rest = resume_rest;
        self.text_start = resume_rest.start;
        self.prev_char = new_prev;
    }

    /// `skipChar`: the current character, which began no inline, taken as pending text.
    fn skip_char(&mut self, src: &Src) {
        self.prev_char = self.rest.front(src);
        self.rest = self.rest.drop1(src);
    }

    /// `skipText`: the current character and the characters after it that cannot begin an inline
    /// taken as pending text, the last of them the previous character.
    fn skip_text(&mut self, src: &Src, latex_math: bool) {
        let rest = self
            .rest
            .drop1(src)
            .skip_while(src, |c| !may_begin_inline(latex_math, c));
        // The stretch stays within one line, since a line ending may begin an inline, so the
        // character before the new position is the last one consumed.
        self.prev_char = src
            .char_before(rest.start)
            .unwrap_or_else(|| self.rest.front(src));
        self.rest = rest;
    }

    /// `skipPast newRest newPrev`: several characters taken as pending text at once.
    fn skip_past(&mut self, new_rest: Cur, new_prev: char) {
        self.rest = new_rest;
        self.prev_char = new_prev;
    }

    /// `parseCode? cur`: inline code at `cur` (CommonMark §6.1), an opening backtick sequence, the
    /// content and a closing sequence of the same length; the `Inline.code` and the position after
    /// it. Each search records the start of every backtick sequence it passes, by length; once one
    /// has reached the end of the input, a search for a length whose last sequence is at or
    /// before the opener fails at once.
    fn parse_code(&mut self, src: &Src, cur: Cur) -> Option<(Inline, usize)> {
        let stop = cur.stop;
        let start = cur.start;
        let (open_len, p) = count_sequence(src, cur, '`');
        if open_len == 0 {
            return None;
        }
        if self.backticks_scanned {
            match self.last_backtick_sequence.get(&Nat::small(open_len)) {
                Some(last) if pos_offset(last) <= start => return None,
                Some(_) => {}
                None => return None,
            }
        }
        let open_ticks = src.clamped(start, p);
        let mut rest = src.cursor(p, stop);
        while !rest.is_empty() {
            if rest.front_q(src) == Some('`') {
                let q = rest.start;
                let (seq_len, q_after) = count_sequence(src, rest, '`');
                // A search that began later may have passed a later sequence already, so the
                // entry only moves forward.
                let key = Nat::small(seq_len);
                if !self
                    .last_backtick_sequence
                    .get(&key)
                    .is_some_and(|last| q <= pos_offset(last))
                {
                    let m = std::mem::replace(&mut self.last_backtick_sequence, HashMap::empty());
                    self.last_backtick_sequence = m.insert(key, pos_at(q));
                }
                if seq_len == open_len {
                    let content = InlineCodeContent::mk(src.lines_between(p, q));
                    let code = Inline::code(open_ticks, content, src.clamped(q, q_after));
                    return Some((code, q_after));
                }
                rest = src.cursor(q_after, stop);
            } else {
                rest = rest.drop1(src);
            }
        }
        self.backticks_scanned = true;
        None
    }

    /// `finalizeTokens`: the pending text flushed; the tokens.
    fn finalize_tokens(&self) -> Vec<Tok> {
        let mut out = self.out.clone();
        push_tok_text(&mut out, self.text_start, self.rest.start);
        out
    }

    /// `openBracket bang? bracket resumeRest`: a `[` or `![` emitted as a text token and pushed
    /// on the bracket stack, the input resumed after the `[`.
    fn open_bracket(
        &mut self,
        bang: Option<(usize, usize)>,
        bracket: (usize, usize),
        resume_rest: Cur,
    ) {
        let start = bang.unwrap_or(bracket).0;
        push_tok_text(&mut self.out, self.text_start, start);
        let tok_idx = Nat::small(self.out.len());
        self.out
            .push(Tok::Inline(Inline::text(clamped(start, bracket.1))));
        self.brackets.push(Bracket {
            tok_idx,
            bang,
            open: bracket,
            active: true,
        });
        self.rest = resume_rest;
        self.text_start = bracket.1;
        self.prev_char = '[';
    }

    /// `closeBracket closeBracket`: a `]` (the *look for link or image* procedure). With an active
    /// opener and a link target or reference after the `]`, the tokens since the opener become the
    /// text of a link or image that replaces them, and a link deactivates every earlier `[`;
    /// otherwise the `]` is text. The opener is popped in either case. `here`: the source that the input is in.
    fn close_bracket(&mut self, ctx: &Ctx, here: &Src, close: (usize, usize)) {
        let src = &ctx.src;
        let Some(opener) = self.brackets.last().cloned() else {
            self.skip_char(here);
            return;
        };
        if !opener.active {
            self.brackets.pop();
            self.skip_char(here);
            return;
        }
        let after_close = close.1;
        match parse_link_suffix(ctx, opener.open, close, after_close) {
            Some((target, after)) => {
                let mut out = std::mem::take(&mut self.out);
                push_tok_text(&mut out, self.text_start, close.0);
                let tok_idx = opener.tok_idx.cut();
                let from = (tok_idx + 1).min(out.len());
                let tok_idx = tok_idx.min(out.len());
                let interior = LArray::from_vec(process_emphasis_toks(src, &out[from..]));
                let inl = match opener.bang {
                    Some(bang) => Inline::image(
                        subslice(bang),
                        subslice(opener.open),
                        interior,
                        subslice(close),
                        target,
                    ),
                    None => Inline::link(subslice(opener.open), interior, subslice(close), target),
                };
                out.truncate(tok_idx);
                out.push(Tok::Inline(inl));
                self.out = out;
                self.brackets.pop();
                if opener.bang.is_none() {
                    let n = self.brackets.len();
                    deactivate_from(&mut self.brackets, n);
                }
                self.rest = src.cursor(after, src.stop_pos());
                self.goes_on_in(src);
                self.text_start = after;
                self.prev_char = src.char_before(after).unwrap_or(')');
            }
            None => {
                self.brackets.pop();
                self.skip_char(here);
            }
        }
    }

    /// `tokenizeInlines`: the inline content as a flat sequence of finished non-emphasis inlines
    /// and unprocessed emphasis delimiter sequences.
    fn tokenize(&mut self, ctx: &Ctx) -> Vec<Tok> {
        let src = &ctx.src;
        let stop = src.stop_pos();
        let own = self.rest_src.clone();
        let own = Src::new(src.s, &own);
        loop {
            let here = if self.is_in(src) { src } else { &own };
            // The subslice of the current character, which exists exactly when input remains.
            let Some(char_sub) = self.rest.char_subslice_q(here) else {
                break;
            };
            let rest = self.rest;
            let c = rest.front(here);
            let cursor = rest.start;
            let rest_next = rest.drop1(here);
            if c == '\\' && !rest_next.is_empty() {
                let next_c = rest_next.front(here);
                let rest_after_esc = rest_next.drop1(here);
                if let Some(((ea, eb), after_ending)) = rest_next.parse_line_ending_q(here) {
                    // A backslash before a line ending is a hard line break (§6.7).
                    let br = Inline::hard_break(subslice(char_sub), src.subslice(ea, eb));
                    self.recognize(Tok::Inline(br), cursor, after_ending, ' ');
                } else if is_ascii_punctuation(next_c) {
                    let escaped = match rest_next.char_subslice_q(here) {
                        Some(e) => subslice(e),
                        None => src.clamped(rest_next.start, rest_after_esc.start),
                    };
                    let esc = Inline::escape(subslice(char_sub), escaped);
                    self.recognize(Tok::Inline(esc), cursor, rest_after_esc, next_c);
                } else {
                    self.skip_char(here);
                }
            } else if c == '`' {
                match self.parse_code(here, rest) {
                    Some((code, after)) => {
                        self.recognize(Tok::Inline(code), cursor, src.cursor(after, stop), '`');
                        self.goes_on_in(src)
                    }
                    None => {
                        let (_, seq_end) = count_sequence(here, rest, '`');
                        self.skip_past(src.cursor(seq_end, stop), '`');
                        self.goes_on_in(src)
                    }
                }
            } else if c == '!' && rest_next.front_q(here) == Some('[') {
                match rest_next.char_subslice_q(here) {
                    Some(bracket) => {
                        self.open_bracket(Some(char_sub), bracket, rest_next.drop1(here))
                    }
                    None => self.skip_char(here),
                }
            } else if c == '[' {
                self.open_bracket(None, char_sub, rest_next);
            } else if c == ']' {
                self.close_bracket(ctx, here, char_sub);
            } else if c == '<' {
                let html = match parse_autolink(here, rest) {
                    Some(autolink) => Some(autolink),
                    None => {
                        let mut memo = self.html_scans;
                        let html = parse_raw_html(here, rest, &mut memo);
                        self.html_scans = memo;
                        html
                    }
                };
                match html {
                    Some((inl, after)) => {
                        self.recognize(Tok::Inline(inl), cursor, src.cursor(after, stop), '>');
                        self.goes_on_in(src)
                    }
                    None => self.skip_char(here),
                }
            } else if c == '&' {
                match parse_character_reference(here, rest) {
                    Some((entity, after)) => {
                        self.recognize(Tok::Inline(entity), cursor, src.cursor(after, stop), ';');
                        self.goes_on_in(src)
                    }
                    None => self.skip_char(here),
                }
            } else if let Some(((ea, eb), after_ending)) = rest.parse_line_ending_q(here) {
                // A line ending is a soft break, or with two or more trailing spaces a hard break
                // (§6.7); the trailing spaces are dropped in either case (§4.8).
                let mut q = cursor;
                let mut spaces = 0;
                while self.text_start < q {
                    match src.prev_q(q) {
                        Some(p) if src.get_q(p) == Some(' ') => {
                            q = p;
                            spaces += 1;
                        }
                        _ => break,
                    }
                }
                let ending = src.subslice(ea, eb);
                if spaces >= 2 {
                    let br = Inline::hard_break(src.clamped(q, cursor), ending);
                    self.recognize(Tok::Inline(br), q, after_ending, ' ');
                } else {
                    self.recognize(
                        Tok::Inline(Inline::soft_break(ending)),
                        q,
                        after_ending,
                        '\n',
                    );
                }
            } else if c == '$' && ctx.latex_math {
                // One or two dollar signs are a math delimiter (md4c's rules), which may open after
                // whitespace or punctuation and close before them or the end of the input. Longer
                // sequences are text.
                let (n, seq_end) = count_sequence(here, rest, c);
                let seq_end_rest = src.cursor(seq_end, stop);
                if n <= 2 {
                    let can_open = is_unicode_whitespace(self.prev_char)
                        || is_unicode_punctuation(self.prev_char);
                    let can_close = match seq_end_rest.front_q(src) {
                        None => true,
                        Some(d) => is_unicode_whitespace(d) || is_unicode_punctuation(d),
                    };
                    let seq = Seq {
                        start: cursor,
                        ch: c,
                        orig_len: Nat::small(n),
                        can_open,
                        can_close,
                    };
                    self.recognize(Tok::Delim(seq), cursor, seq_end_rest, c);
                    self.goes_on_in(src)
                } else {
                    self.skip_past(seq_end_rest, c);
                    self.goes_on_in(src);
                }
            } else if c == '*' || c == '_' {
                let (n, seq_end) = count_sequence(here, rest, c);
                let seq_end_rest = src.cursor(seq_end, stop);
                let next_c = seq_end_rest.front_q(src).unwrap_or(' ');
                let (can_open, can_close) = classify_delim(c, self.prev_char, next_c);
                let seq = Seq {
                    start: cursor,
                    ch: c,
                    orig_len: Nat::small(n),
                    can_open,
                    can_close,
                };
                self.recognize(Tok::Delim(seq), cursor, seq_end_rest, c);
                self.goes_on_in(src)
            } else {
                self.skip_text(here, ctx.latex_math);
            }
        }
        self.finalize_tokens()
    }
}

/// `mayBeginInline extensions c`: whether `c` may begin an inline construct or a line ending.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.mayBeginInline",
    boxed
)]
pub fn may_begin_inline(latex_math: bool, c: char) -> bool {
    matches!(
        c,
        '\\' | '`' | '!' | '[' | ']' | '<' | '&' | '*' | '_' | '\n' | '\r'
    ) || (latex_math && c == '$')
}

/// `parseInlines refs src extensions`: the inline content of `src` (a paragraph or a heading's
/// content) as a flat array of inlines.
#[lean_obj::lean_export("Lean.Markdown.parseInlines", boxed)]
pub fn parse_inlines(s: Slice, refs: Obj, src: InlineSource, extensions: bool) -> LArray<Inline> {
    let ctx = InlineContext::mk(refs, src, extensions);
    let ctx = Ctx::of(&s, &ctx);
    let toks = TState::init(&ctx.src).tokenize(&ctx);
    LArray::from_vec(process_emphasis_toks(&ctx.src, &toks))
}

/// A `TokenizeM` result: the value and the state.
fn tokenize_m<T: Value>(v: T, st: &TState) -> Prod<T, InlineTokenizerState> {
    Prod::new(v, st.to_lean())
}

/// `()`.
fn unit() -> Obj {
    Obj::boxed(0)
}

/// `countSequence cur c`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.countSequence",
    boxed
)]
pub fn count_sequence_export(s: &Slice, cur: InlineCursor, c: char) -> Prod<Nat, SlicePos> {
    let src = Src::new(s, cur.source());
    let (n, after) = count_sequence(&src, Cur::of(&cur), c);
    Prod::new(Nat::small(n), pos_at(after))
}

/// `parseCharacterReference? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseCharacterReference?"
)]
pub fn parse_character_reference_q(s: Slice, cur: InlineCursor) -> LOption<Prod<Inline, SlicePos>> {
    let src = Src::new(&s, cur.source());
    LOption::from_option(
        parse_character_reference(&src, Cur::of(&cur)).map(|(i, p)| Prod::new(i, pos_at(p))),
    )
}

/// `parseAutolinkUri? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseAutolinkUri?",
    boxed
)]
pub fn parse_autolink_uri_q(s: &Slice, cur: InlineCursor) -> LOption<SlicePos> {
    let src = Src::new(s, cur.source());
    LOption::from_option(parse_autolink_uri(&src, Cur::of(&cur)).map(pos_at))
}

/// `parseAutolinkEmail? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseAutolinkEmail?",
    boxed
)]
pub fn parse_autolink_email_q(s: &Slice, cur: InlineCursor) -> LOption<SlicePos> {
    let src = Src::new(s, cur.source());
    LOption::from_option(parse_autolink_email(&src, Cur::of(&cur)).map(pos_at))
}

/// `parseAutolink? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseAutolink?",
    boxed
)]
pub fn parse_autolink_q(s: &Slice, cur: InlineCursor) -> LOption<Prod<Inline, SlicePos>> {
    let src = Src::new(s, cur.source());
    LOption::from_option(parse_autolink(&src, Cur::of(&cur)).map(|(i, p)| Prod::new(i, pos_at(p))))
}

/// `parseRawHtml? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseRawHtml?",
    boxed
)]
pub fn parse_raw_html_q(
    s: &Slice,
    cur: InlineCursor,
    memo: HtmlScanMemo,
) -> Prod<LOption<Prod<Inline, SlicePos>>, HtmlScanMemo> {
    let src = Src::new(s, cur.source());
    let mut m = Memo::of(&memo);
    let html = parse_raw_html(&src, Cur::of(&cur), &mut m);
    Prod::new(
        LOption::from_option(html.map(|(i, p)| Prod::new(i, pos_at(p)))),
        m.to_lean(),
    )
}

/// `skipInlineWs cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.skipInlineWs",
    boxed
)]
pub fn skip_inline_ws_export(s: &Slice, cur: InlineCursor) -> SlicePos {
    let src = Src::new(s, cur.source());
    pos_at(skip_inline_ws(&src, Cur::of(&cur)))
}

/// `parseInlineLinkTarget? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseInlineLinkTarget?",
    boxed
)]
pub fn parse_inline_link_target_q(
    s: &Slice,
    cur: InlineCursor,
) -> LOption<Prod<LinkDestination, Prod<LOption<LinkTitle>, SlicePos>>> {
    let src = Src::new(s, cur.source());
    LOption::from_option(
        parse_inline_link_target(&src, Cur::of(&cur))
            .map(|(d, t, p)| Prod::new(d, Prod::new(LOption::from_option(t), pos_at(p)))),
    )
}

/// `classifyDelim ch prevChar nextChar`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.classifyDelim",
    boxed
)]
pub fn classify_delim_export(ch: char, prev_char: char, next_char: char) -> Prod<Obj, Obj> {
    let (can_open, can_close) = classify_delim(ch, prev_char, next_char);
    Prod::new(
        Obj::boxed(can_open as usize),
        Obj::boxed(can_close as usize),
    )
}

/// `linkRef label`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.linkRef",
    boxed
)]
pub fn link_ref_export(s: &Slice, label: &Lines, ctx: &InlineContext) -> LOption<RefTarget> {
    LOption::from_option(link_ref(&Ctx::of(s, ctx), label))
}

/// `parseLinkSuffix? openBracket closeBracket afterClose`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseLinkSuffix?",
    boxed
)]
pub fn parse_link_suffix_q(
    s: &Slice,
    open_bracket: Subslice,
    close_bracket: Subslice,
    after_close: SlicePos,
    ctx: &InlineContext,
) -> LOption<Prod<LinkTarget, SlicePos>> {
    let ctx = Ctx::of(s, ctx);
    let r = parse_link_suffix(
        &ctx,
        bounds(&open_bracket),
        bounds(&close_bracket),
        pos_offset(&after_close),
    );
    LOption::from_option(r.map(|(t, p)| Prod::new(t, pos_at(p))))
}

/// `parseLinkSuffix?.inlineForm afterCloseRest`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseLinkSuffix?.inlineForm",
    boxed
)]
pub fn parse_link_suffix_q_inline_form(
    s: &Slice,
    after_close_rest: &InlineCursor,
    ctx: &InlineContext,
) -> LOption<Prod<LinkTarget, SlicePos>> {
    let ctx = Ctx::of(s, ctx);
    let r = inline_form(&ctx, Cur::of(after_close_rest));
    LOption::from_option(r.map(|(t, p)| Prod::new(t, pos_at(p))))
}

/// `parseLinkSuffix?.referenceForm afterCloseRest`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseLinkSuffix?.referenceForm",
    boxed
)]
pub fn parse_link_suffix_q_reference_form(
    s: &Slice,
    open_bracket: Subslice,
    close_bracket: Subslice,
    after_close: SlicePos,
    after_close_rest: InlineCursor,
    ctx: &InlineContext,
) -> LOption<Prod<LinkTarget, SlicePos>> {
    let ctx = Ctx::of(s, ctx);
    let r = reference_form(
        &ctx,
        &Src::new(s, after_close_rest.source()),
        bounds(&open_bracket),
        bounds(&close_bracket),
        pos_offset(&after_close),
        Cur::of(&after_close_rest),
    );
    LOption::from_option(r.map(|(t, p)| Prod::new(t, pos_at(p))))
}

/// `parseLinkSuffix?.shortcutForm`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseLinkSuffix?.shortcutForm",
    boxed
)]
pub fn parse_link_suffix_q_shortcut_form(
    s: &Slice,
    open_bracket: Subslice,
    close_bracket: Subslice,
    after_close: SlicePos,
    ctx: &InlineContext,
) -> LOption<Prod<LinkTarget, SlicePos>> {
    let ctx = Ctx::of(s, ctx);
    let r = shortcut_form(
        &ctx,
        bounds(&open_bracket),
        bounds(&close_bracket),
        pos_offset(&after_close),
    );
    LOption::from_option(r.map(|(t, p)| Prod::new(t, pos_at(p))))
}

/// `parseLinkSuffix?.interiorLabel?`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseLinkSuffix?.interiorLabel?",
    boxed
)]
pub fn parse_link_suffix_q_interior_label_q(
    s: &Slice,
    open_bracket: Subslice,
    close_bracket: Subslice,
    ctx: &InlineContext,
) -> LOption<Lines> {
    let ctx = Ctx::of(s, ctx);
    LOption::from_option(interior_label(
        &ctx,
        bounds(&open_bracket),
        bounds(&close_bracket),
    ))
}

/// `instInhabitedBracketOpener.default`: token 0, no `!`, the empty subslice at `s.endPos` as its
/// `[`, active.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedBracketOpener.default", boxed)]
pub fn inst_inhabited_bracket_opener_default(s: &Slice) -> BracketOpener {
    let end = slice_bytes(s).len();
    Bracket {
        tok_idx: Nat::small(0),
        bang: None,
        open: (end, end),
        active: true,
    }
    .to_lean()
}

/// `instInhabitedBracketOpener`: its default.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.instInhabitedBracketOpener",
    boxed
)]
pub fn inst_inhabited_bracket_opener(s: &Slice) -> Inhabited<BracketOpener> {
    Inhabited::mk(inst_inhabited_bracket_opener_default(s))
}

/// `InlineTokenizerState.init src`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.InlineTokenizerState.init",
    boxed,
    red_arg(x1)
)]
pub fn inline_tokenizer_state_init(_s: &Slice, src: InlineSource) -> InlineTokenizerState {
    use crate::data::data::markdown::inline_source::{
        inline_source_start_pos, inline_source_stop_pos,
    };
    let start = inline_source_start_pos(_s, &src);
    let stop = inline_source_stop_pos(_s, &src);
    let rest = crate::data::data::markdown::inline_cursor::inline_source_cursor(
        _s,
        src,
        start.clone(),
        stop,
    );
    InlineTokenizerState::mk(
        LArray::from_vec(Vec::new()),
        rest,
        start,
        ' ' as u32,
        LArray::from_vec(Vec::new()),
        HashMap::empty(),
        false,
        Memo::default().to_lean(),
    )
}

/// `recognize tok matchStart resumeRest newPrev`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.recognize",
    boxed,
    red_arg(x1, x2, x3, x4, x6),
    red_arg_boxed
)]
pub fn recognize_export(
    _s: &Slice,
    tok: InlineTok,
    match_start: SlicePos,
    resume_rest: InlineCursor,
    new_prev: char,
    _ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<Obj, InlineTokenizerState> {
    let mut t = TState::of(&st);
    let rest = Cur::of(&resume_rest);
    t.recognize(Tok::of(&tok), pos_offset(&match_start), rest, new_prev);
    t.set_rest(&resume_rest);
    tokenize_m(unit(), &t)
}

/// `skipChar`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.skipChar",
    boxed,
    red_arg(x0 borrowed, x2),
    red_arg_boxed
)]
pub fn skip_char_export(
    s: &Slice,
    _ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<Obj, InlineTokenizerState> {
    let mut t = TState::of(&st);
    t.skip_char(&Src::new(s, st.rest().source()));
    tokenize_m(unit(), &t)
}

/// `skipText`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.skipText",
    boxed
)]
pub fn skip_text_export(
    s: &Slice,
    ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<Obj, InlineTokenizerState> {
    let mut t = TState::of(&st);
    t.skip_text(&Src::new(s, st.rest().source()), ctx.extensions());
    tokenize_m(unit(), &t)
}

/// `skipPast newRest newPrev`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.skipPast",
    boxed,
    red_arg(x1, x2, x4),
    red_arg_boxed
)]
pub fn skip_past_export(
    _s: &Slice,
    new_rest: InlineCursor,
    new_prev: char,
    _ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<Obj, InlineTokenizerState> {
    let mut t = TState::of(&st);
    t.skip_past(Cur::of(&new_rest), new_prev);
    t.set_rest(&new_rest);
    tokenize_m(unit(), &t)
}

/// `parseCode? cur`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.parseCode?",
    boxed
)]
pub fn parse_code_q(
    s: &Slice,
    cur: InlineCursor,
    _ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<LOption<Prod<Inline, SlicePos>>, InlineTokenizerState> {
    let src = Src::new(s, cur.source());
    let mut t = TState::of(&st);
    let code = t.parse_code(&src, Cur::of(&cur));
    tokenize_m(
        LOption::from_option(code.map(|(i, p)| Prod::new(i, pos_at(p)))),
        &t,
    )
}

/// `finalizeTokens`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.finalizeTokens",
    boxed,
    red_arg(x2)
)]
pub fn finalize_tokens_export(
    _s: &Slice,
    _ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<LArray<InlineTok>, InlineTokenizerState> {
    let toks = toks_to_lean(&TState::of(&st).finalize_tokens());
    Prod::new(toks, st)
}

/// `openBracket bang? bracket resumeRest`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.openBracket",
    boxed,
    red_arg(x1, x2, x3, x5)
)]
pub fn open_bracket_export(
    _s: &Slice,
    bang_q: LOption<Subslice>,
    bracket: Subslice,
    resume_rest: InlineCursor,
    _ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<Obj, InlineTokenizerState> {
    let mut t = TState::of(&st);
    let bang = bang_q.get().map(bounds);
    t.open_bracket(bang, bounds(&bracket), Cur::of(&resume_rest));
    t.set_rest(&resume_rest);
    tokenize_m(unit(), &t)
}

/// `closeBracket closeBracket`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.closeBracket",
    boxed
)]
pub fn close_bracket_export(
    s: &Slice,
    close_bracket: Subslice,
    ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<Obj, InlineTokenizerState> {
    let ctx = Ctx::of(s, ctx);
    let mut t = TState::of(&st);
    let here = Src::new(s, st.rest().source());
    t.close_bracket(&ctx, &here, bounds(&close_bracket));
    tokenize_m(unit(), &t)
}

/// `closeBracket.deactivateBelow brackets isLink`: after a link forms, every `[` opener still on
/// the stack deactivated (a link may not contain a link).
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.closeBracket.deactivateBelow",
    boxed,
    red_arg(x1, x2),
    red_arg_boxed
)]
pub fn close_bracket_deactivate_below(
    _s: &Slice,
    brackets: LArray<BracketOpener>,
    is_link: bool,
) -> LArray<BracketOpener> {
    if !is_link {
        return brackets;
    }
    let n = brackets.len();
    deactivate_from_export(brackets, n)
}

/// `closeBracket.deactivateFrom brackets i`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.closeBracket.deactivateFrom",
    erased = [3],
    boxed,
    red_arg(x1, x2)
)]
pub fn close_bracket_deactivate_from(
    _s: &Slice,
    brackets: LArray<BracketOpener>,
    i: Nat,
) -> LArray<BracketOpener> {
    let below = i.cut().min(brackets.len());
    deactivate_from_export(brackets, below)
}

/// `deactivateFrom brackets i` on Lean openers: only the deactivated openers change.
fn deactivate_from_export(brackets: LArray<BracketOpener>, i: usize) -> LArray<BracketOpener> {
    let mut native: Vec<Bracket> = brackets.iter().map(Bracket::of).collect();
    deactivate_from(&mut native, i);
    let mut out = brackets;
    for (k, b) in native.iter().enumerate() {
        if !b.active && out.as_slice()[k].active() {
            let changed = out.as_slice()[k].clone().with_active(false);
            out = out.set(k, changed);
        }
    }
    out
}

/// `tokenizeInlines`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.Inline.0.Lean.Markdown.tokenizeInlines",
    boxed
)]
pub fn tokenize_inlines(
    s: Slice,
    ctx: &InlineContext,
    st: InlineTokenizerState,
) -> Prod<LArray<InlineTok>, InlineTokenizerState> {
    let ctx = Ctx::of(&s, ctx);
    let mut t = TState::of(&st);
    let toks = t.tokenize(&ctx);
    tokenize_m(toks_to_lean(&toks), &t)
}
