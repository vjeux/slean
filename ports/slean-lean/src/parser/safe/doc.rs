//! Port of Lean v4.35.0's `src/Lean/DocString/Parser.lean` (the Verso docstring parser; Copyright
//! Lean FRO, LLC, Apache 2.0) on lean-obj's safe API: the parser functions over `ParserContext`
//! and `ParserState`, as the rest of the parser's safe port. The trees it builds are those
//! `src/Lean/DocString/Syntax.lean` declares (`Lean.Doc.Syntax.*`).

#![forbid(unsafe_code)]

use super::basic::{self as b, CharPred};
use super::types::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::Option as LOption;
use lean_types::containers::{List, Prod};
use lean_types::init::core::{Sum, SumView};
use lean_types::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoApi, SourceInfoView, Syntax, SyntaxApi, SyntaxView,
};
use lean_types::lean::data::position::{FileMap, FileMapApi, Position, PositionApi};
use lean_types::lean::doc_string::parser::{
    BlockCtxt, BlockCtxtApi, InList, InListApi, InlineCtxt, InlineCtxtApi, OrderedListType,
    UnorderedListType,
};
use lean_types::lean::parser::types::{
    Error, ErrorApi, InputContext, InputContextApi, ParserContext, ParserState, ParserStateApi,
};
use lean_types::prelude::*;
use slean_base::chars::is_whitespace;
use slean_base::number::Cut;

// ---------------------------------------------------------------------------------------------
// Helpers

fn ls(s: &str) -> LString {
    LString::new(s)
}

fn input(c: &ParserContext) -> &InputContext {
    input_of(c)
}

fn at_end(c: &ParserContext, i: usize) -> bool {
    input_at_end(input(c), i)
}

fn get(c: &ParserContext, i: usize) -> u32 {
    input_get(input(c), i)
}

fn ch(u: u32) -> char {
    char::from_u32(u).unwrap_or('A')
}

/// A dotted name.
fn qn(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |p, x| Name::str(p, ls(x)))
}

/// `` `Lean.Doc.Syntax.k ``.
fn syn(k: &str) -> Name {
    qn(&format!("Lean.Doc.Syntax.{k}"))
}

/// `strLitKind`.
fn str_lit_kind() -> Name {
    qn("str")
}

/// `numLitKind`.
fn num_lit_kind() -> Name {
    qn("num")
}

/// A parser function written in Rust.
pub trait PFn: Fn(&ParserContext, ParserState) -> ParserState + 'static {}
impl<F: Fn(&ParserContext, ParserState) -> ParserState + 'static> PFn for F {}

/// A Lean closure over a Rust parser function, for the combinators of `basic` (these closures
/// never leave the parse that builds them).
fn rs(f: impl PFn) -> Closure {
    Closure::from_fn_local(2, move |args| {
        let c = ParserContext::from_obj(args[0].clone());
        let s = ParserState::from_obj(args[1].clone());
        f(&c, s).into_obj()
    })
}

/// `f s` unless `s` failed (`andthenFn`'s second half).
fn ok(s: ParserState, f: impl FnOnce(ParserState) -> ParserState) -> ParserState {
    if has_error(&s) { s } else { f(s) }
}

/// `p₁ <|> p₂ <|> …` (`orelseFn`, right-nested).
fn alternatives(mut alts: Vec<Closure>, c: &ParserContext, s: ParserState) -> ParserState {
    let last = alts.pop().expect("at least one alternative");
    let chain = alts.into_iter().rev().fold(last, |rest, p| {
        rs(move |c, s| b::orelse_fn(p.clone(), rest.clone(), c.clone(), s))
    });
    run(&chain, c, s)
}

fn atomic_fn(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    b::atomic_fn(&rs(p), c, s)
}

fn many_fn(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    b::many_fn(&rs(p), c, s)
}

fn many1_fn(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    b::many1_fn(&rs(p), c, s)
}

fn optional_fn(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    b::optional_fn(rs(p), c.clone(), s)
}

fn lookahead_fn(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    b::lookahead_fn(&rs(p), c, s)
}

fn not_followed_by_fn(p: impl PFn, msg: &str, c: &ParserContext, s: ParserState) -> ParserState {
    b::not_followed_by_fn(&rs(p), &ls(msg), c, s)
}

fn node_fn(
    k: Name,
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = p(c, s);
    mk_node(s, k, ini_sz)
}

/// `recoverFn p recover`, `recover` given the recovery context's initial stack size and position.
fn recover_fn(
    p: impl PFn,
    recover: impl Fn(usize, &PosRaw, &ParserContext, ParserState) -> ParserState + 'static,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    use lean_types::lean::parser::basic::{RecoveryContext, RecoveryContextApi};
    let recover = std::rc::Rc::new(recover);
    let handler = Closure::from_fn_local(1, move |args| {
        let rctx = RecoveryContext::from_obj(args[0].clone());
        let (sz, p0) = (
            rctx.initial_size().to_small().unwrap_or(0),
            rctx.initial_pos().clone(),
        );
        let recover = recover.clone();
        rs(move |c, s| recover(sz, &p0, c, s)).into_obj()
    });
    b::recover_fn(&rs(p), &handler, c, s)
}

fn take_while(p: fn(u32) -> bool, c: &ParserContext, s: ParserState) -> ParserState {
    b::take_while_fn(CharPred::Rust(p), c, s)
}

fn take_until(p: fn(u32) -> bool, c: &ParserContext, s: ParserState) -> ParserState {
    b::take_until_fn(CharPred::Rust(p), c, s)
}

/// `satisfyFn p errorMsg`.
fn satisfy(p: impl Fn(u32) -> bool, msg: &str, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        mk_eoi_error(s, List::nil())
    } else if p(get(c, i)) {
        next(s, input(c), i)
    } else {
        mk_unexpected_error(s, ls(msg), List::nil(), true)
    }
}

/// `chFn c` (no trailing whitespace): the character as an atom.
fn ch_fn(x: char, c: &ParserContext, s: ParserState) -> ParserState {
    b::ch_fn(x as u32, false, c, s)
}

/// `chFn ' ' <|> chFn '\n'`.
fn space_or_newline(c: &ParserContext, s: ParserState) -> ParserState {
    alternatives(
        vec![rs(|c, s| ch_fn(' ', c, s)), rs(|c, s| ch_fn('\n', c, s))],
        c,
        s,
    )
}

/// `takeWhileFn (· == ' ')`.
pub fn eat_spaces(c: &ParserContext, s: ParserState) -> ParserState {
    take_while(|x| x == ' ' as u32, c, s)
}

// ---------------------------------------------------------------------------------------------
// Combinators

/// `atLeastAux n p`.
pub fn at_least_aux(n: usize, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let mut n = n;
    let mut s = s;
    loop {
        let ini_sz = state_stack_size(&s);
        let ini_pos = s.pos().clone();
        s = run(p, c, s);
        if has_error(&s) {
            return if is_at(&s, &ini_pos) && n == 0 {
                restore(s, ini_sz, ini_pos)
            } else {
                s
            };
        }
        if is_at(&s, &ini_pos) {
            return mk_unexpected_error(
                s,
                ls(
                    "invalid 'atLeast' parser combinator application, parser did not consume anything",
                ),
                List::nil(),
                true,
            );
        }
        if state_stack_size(&s) > ini_sz + 1 {
            s = mk_node(s, b::null_kind(), ini_sz);
        }
        n = n.saturating_sub(1);
    }
}

/// `atLeastFn n p`.
pub fn at_least_fn(n: usize, p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = at_least_aux(n, &rs(p), c, s);
    mk_node(s, b::null_kind(), ini_sz)
}

/// `skipFn`: does nothing.
pub fn skip_fn(_c: &ParserContext, s: ParserState) -> ParserState {
    s
}

/// `repFn n p`: `p` `n` times.
pub fn rep_fn(
    n: usize,
    p: impl Fn(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let mut s = s;
    for _ in 0..n {
        s = p(c, s);
        if has_error(&s) {
            return s;
        }
    }
    s
}

/// `satisfyFn' p errorMsg`: like `satisfyFn`, with no special handling of the end of input.
pub fn satisfy_fn_prime(
    p: impl Fn(u32) -> bool,
    msg: &str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let i = state_pos(&s);
    if !at_end(c, i) && p(get(c, i)) {
        next(s, input(c), i)
    } else {
        mk_unexpected_error(s, ls(msg), List::nil(), true)
    }
}

/// `atMostAux n p msg`.
fn at_most_aux(n: Cut, p: &Closure, msg: &str, c: &ParserContext, s: ParserState) -> ParserState {
    let mut n = n;
    let mut s = s;
    loop {
        let ini_sz = state_stack_size(&s);
        let ini_pos = s.pos().clone();
        if n == 0 {
            return b::not_followed_by_fn(p, &ls(msg), c, s);
        }
        s = run(p, c, s);
        if has_error(&s) {
            return if is_at(&s, &ini_pos) {
                restore(s, ini_sz, ini_pos)
            } else {
                s
            };
        }
        if is_at(&s, &ini_pos) {
            return mk_unexpected_error(
                s,
                ls(
                    "invalid 'atMost' parser combinator application, parser did not consume anything",
                ),
                List::nil(),
                true,
            );
        }
        if state_stack_size(&s) > ini_sz + 1 {
            s = mk_node(s, b::null_kind(), ini_sz);
        }
        n = n - 1;
    }
}

/// `atMostFn n p msg`.
pub fn at_most_fn(
    n: impl Into<Cut>,
    p: impl PFn,
    msg: &str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = at_most_aux(n.into(), &rs(p), msg, c, s);
    mk_node(s, b::null_kind(), ini_sz)
}

/// `satisfyEscFn p errorMsg`: like `satisfyFn`, letting any escape sequence through.
pub fn satisfy_esc_fn(
    p: impl Fn(u32) -> bool,
    msg: &str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        mk_eoi_error(s, List::nil())
    } else if get(c, i) == '\\' as u32 {
        let s = next(s, input(c), i);
        let i = state_pos(&s);
        if at_end(c, i) {
            mk_eoi_error(s, List::nil())
        } else {
            next(s, input(c), i)
        }
    } else if p(get(c, i)) {
        next(s, input(c), i)
    } else {
        mk_unexpected_error(s, ls(msg), List::nil(), true)
    }
}

/// `takeUntilEscFn p`: up to a character satisfying `p`, escapes skipped.
pub fn take_until_esc_fn(
    p: impl Fn(u32) -> bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let mut s = s;
    loop {
        let i = state_pos(&s);
        if at_end(c, i) {
            return s;
        }
        if get(c, i) == '\\' as u32 {
            s = next(s, input(c), i);
            let i = state_pos(&s);
            if at_end(c, i) {
                return mk_eoi_error(s, List::nil());
            }
            s = next(s, input(c), i);
        } else if p(get(c, i)) {
            return s;
        } else {
            s = next(s, input(c), i);
        }
    }
}

/// `ignoreFn p`: `p`, its result discarded.
pub fn ignore_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = run(p, c, s);
    shrink_stack(s, ini_sz)
}

fn ignore(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = p(c, s);
    shrink_stack(s, ini_sz)
}

/// `SourceInfo.original` with empty whitespace at `start` and `stop`.
fn original_at(c: &ParserContext, start: &PosRaw, stop: &PosRaw) -> SourceInfo {
    let ic = input(c);
    SourceInfo::original(
        mk_empty_substring_at(ic, start),
        start.clone(),
        mk_empty_substring_at(ic, stop),
        stop.clone(),
    )
}

/// `withInfoSyntaxFn p infoP`: `p`'s result replaced by `infoP`'s, given `p`'s range.
fn with_info_syntax_fn(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    info_p: impl FnOnce(SourceInfo, &ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let start = s.pos().clone();
    let s = p(c, s);
    let info = original_at(c, &start, s.pos());
    info_p(info, c, shrink_stack(s, ini_sz))
}

/// `unescapeStr str`: a backslash takes the next character literally; a trailing one is dropped.
pub fn unescape_str(s: &str) -> String {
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

/// `asStringAux quoted startPos transform`.
fn as_string_aux(
    quoted: bool,
    start: &PosRaw,
    transform: &dyn Fn(String) -> String,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let stop = s.pos().clone();
    let val = transform(input_extract(input(c), start, &stop).as_str().to_string());
    let val = if quoted {
        slean_init::core_data::init::data::repr::string_quote(ls(&val))
    } else {
        ls(&val)
    };
    push_syntax(s, Syntax::atom(original_at(c, start, &stop), val))
}

/// `asStringFn p quoted transform`: the text `p` consumes as one atom.
pub fn as_string_fn_with(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    quoted: bool,
    transform: &dyn Fn(String) -> String,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let start = s.pos().clone();
    let ini_sz = state_stack_size(&s);
    let s = p(c, s);
    if has_error(&s) {
        s
    } else {
        as_string_aux(quoted, &start, transform, c, shrink_stack(s, ini_sz))
    }
}

/// `asStringFn p`.
pub fn as_string_fn(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    as_string_fn_with(p, false, &|x| x, c, s)
}

/// `asStringFn p (quoted := true)`.
fn as_quoted_fn(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    as_string_fn_with(p, true, &|x| x, c, s)
}

fn to_position(text: &FileMap, p: &PosRaw) -> Position {
    crate::data::data::position::to_position(text.clone(), p)
}

/// `ParserContext.currentColumn c s`: a number of any size, since it's the distance to the last line for a position past the
/// text's lines.
pub fn current_column(c: &ParserContext, s: &ParserState) -> Nat {
    to_position(input(c).file_map(), s.pos()).column().clone()
}

/// `pushColumn`: the current column as a `column` literal with synthetic info here.
fn push_column(c: &ParserContext, s: ParserState) -> ParserState {
    let col = current_column(c, &s);
    let info = SourceInfo::synthetic(s.pos().clone(), s.pos().clone(), false);
    let lit = Syntax::node(
        SourceInfo::none(),
        qn("column"),
        LArray::from_vec(vec![Syntax::atom(info, ls(&col.to_string()))]),
    );
    push_syntax(s, lit)
}

/// `guardColumn p message`.
fn guard_column(
    p: impl Fn(&Nat) -> bool,
    msg: &str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if p(&current_column(c, &s)) {
        s
    } else {
        let at = s.pos().clone();
        mk_error_at(s, msg, at, None)
    }
}

/// `guardMinColumn min`.
fn guard_min_column(min: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    guard_column(
        |x| x >= min,
        &format!("expected column at least {min}"),
        c,
        s,
    )
}

/// `onlyBlockOpeners`: only nestable block openers precede the position on its line.
fn only_block_openers(c: &ParserContext, s: ParserState) -> ParserState {
    let ic = input(c);
    let fm = ic.file_map();
    let p = state_pos(&s);
    let line = to_position(fm, s.pos()).line().clone();
    let line_start = crate::data::data::position::line_start(fm, &line);
    let text = ic.input_string().clone();
    // `c.inputString.pos! lineStart`: the text and the file map needn't be of one file
    let start = slean_init::core_data::init::data::string::basic::string_pos_bang(
        text.clone(),
        &line_start,
    );
    let bytes = text.as_str().as_bytes();
    let end = pos_usize(ic.end_pos());
    let ok = 'scan: {
        let mut i = pos_usize(start.offset());
        while i < p && i < bytes.len() && i < end {
            let x = bytes[i];
            if x.is_ascii_digit() {
                while i < bytes.len() && bytes[i].is_ascii_digit() && i < p {
                    i += 1;
                }
                if i >= bytes.len() {
                    break 'scan false;
                } else if bytes[i] == b'.' || bytes[i] == b')' {
                    i += 1;
                }
            } else if matches!(x, b' ' | b'>' | b'*' | b'+' | b'-') {
                i += 1;
            } else {
                break 'scan false;
            }
        }
        true
    };
    if ok {
        s
    } else {
        let at = s.pos().clone();
        mk_error_at(
            s,
            "beginning of line or sequence of nestable block openers",
            at,
            None,
        )
    }
}

/// `nl`: a newline.
fn nl(c: &ParserContext, s: ParserState) -> ParserState {
    satisfy(|x| x == '\n' as u32, "newline", c, s)
}

/// `fakeAtom str info`.
pub fn fake_atom(str: &str, info: SourceInfo, s: ParserState) -> ParserState {
    push_syntax(s, Syntax::atom(info, ls(str)))
}

/// `fakeAtomHere str`: a fake atom with empty source information at the position.
fn fake_atom_here(str: &str, c: &ParserContext, s: ParserState) -> ParserState {
    with_info_syntax_fn(skip_fn, |info, _, s| fake_atom(str, info, s), c, s)
}

/// `pushMissing`.
fn push_missing(s: ParserState) -> ParserState {
    push_syntax(s, Syntax::missing())
}

/// `strFn str`: exactly `str`, as an atom.
pub fn str_fn(str: &str, c: &ParserContext, s: ParserState) -> ParserState {
    as_string_fn(
        |c, s| {
            let ini_pos = s.pos().clone();
            let ini_sz = state_stack_size(&s);
            let mut s = s;
            // (to the last character, whatever came before it: each that isn't there leaves a `missing`)
            for x in str.chars() {
                s = satisfy(|y| y == x as u32, &x.to_string(), c, s);
            }
            if has_error(&s) {
                mk_error_at(s, &format!("'{str}'"), ini_pos, Some(ini_sz))
            } else {
                s
            }
        },
        c,
        s,
    )
}

/// `unorderedListIndicator type`.
fn unordered_list_indicator(
    ty: UnorderedListType,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let x = match ty {
        UnorderedListType::Asterisk => '*',
        UnorderedListType::Dash => '-',
        UnorderedListType::Plus => '+',
    };
    as_string_fn(move |c, s| ch_fn(x, c, s), c, s)
}

/// `orderedListIndicator type`.
fn ordered_list_indicator(ty: OrderedListType, c: &ParserContext, s: ParserState) -> ParserState {
    let x = match ty {
        OrderedListType::NumDot => '.',
        OrderedListType::ParenAfter => ')',
    };
    as_string_fn(
        move |c, s| {
            let s = b::take_while1_fn(CharPred::Rust(b::is_digit), &ls("digits"), c, s);
            ok(s, |s| ch_fn(x, c, s))
        },
        c,
        s,
    )
}

/// `blankLine`: spaces then a newline, under `blankLine`.
fn blank_line(c: &ParserContext, s: ParserState) -> ParserState {
    node_fn(
        qn("blankLine"),
        |c, s| {
            atomic_fn(
                |c, s| {
                    as_string_fn(
                        |c, s| {
                            let s = eat_spaces(c, s);
                            ok(s, |s| nl(c, s))
                        },
                        c,
                        s,
                    )
                },
                c,
                s,
            )
        },
        c,
        s,
    )
}

/// `endLine`: spaces then the end of the input, discarded.
fn end_line(c: &ParserContext, s: ParserState) -> ParserState {
    ignore(
        |c, s| {
            atomic_fn(
                |c, s| {
                    as_string_fn(
                        |c, s| {
                            let s = eat_spaces(c, s);
                            ok(s, |s| b::eoi_fn(c, s))
                        },
                        c,
                        s,
                    )
                },
                c,
                s,
            )
        },
        c,
        s,
    )
}

const UNORDERED_ALL: [UnorderedListType; 3] = [
    UnorderedListType::Asterisk,
    UnorderedListType::Dash,
    UnorderedListType::Plus,
];
const ORDERED_ALL: [OrderedListType; 2] = [OrderedListType::NumDot, OrderedListType::ParenAfter];

/// `bullet`: any unordered list indicator.
fn bullet(c: &ParserContext, s: ParserState) -> ParserState {
    let alts = UNORDERED_ALL
        .iter()
        .map(|&t| rs(move |c, s| atomic_fn(move |c, s| unordered_list_indicator(t, c, s), c, s)))
        .collect();
    atomic_fn(move |c, s| alternatives_cloned(&alts, c, s), c, s)
}

/// `numbering`: any ordered list indicator.
fn numbering(c: &ParserContext, s: ParserState) -> ParserState {
    let alts = ORDERED_ALL
        .iter()
        .map(|&t| rs(move |c, s| atomic_fn(move |c, s| ordered_list_indicator(t, c, s), c, s)))
        .collect();
    atomic_fn(move |c, s| alternatives_cloned(&alts, c, s), c, s)
}

fn alternatives_cloned(alts: &Vec<Closure>, c: &ParserContext, s: ParserState) -> ParserState {
    alternatives(alts.clone(), c, s)
}

/// `inlineTextChar`: one character of inline text, with escapes and the lookahead for
/// characters that begin other inlines.
pub fn inline_text_char(c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        return mk_eoi_error(s, List::nil());
    }
    let x = ch(get(c, i));
    match x {
        '\\' => {
            let s = next(s, input(c), i);
            let i = state_pos(&s);
            if at_end(c, i) {
                mk_eoi_error(s, List::nil())
            } else {
                next(s, input(c), i)
            }
        }
        '\n' => mk_unexpected_error(s, ls("unexpected newline"), List::nil(), true),
        '*' | '_' | '[' | ']' | '{' | '}' | '`' => mk_unexpected_error(
            s,
            ls(&format!("unexpected '{x}' (use '\\{x}' to escape)")),
            List::from_vec(vec![ls("text")]),
            true,
        ),
        '!' => {
            let s = next(s, input(c), i);
            let j = state_pos(&s);
            if !at_end(c, j) && get(c, j) == '[' as u32 {
                mk_unexpected_error_at(s, "![", pos(i))
            } else {
                s
            }
        }
        '$' => {
            let s = next(s, input(c), i);
            let j = state_pos(&s);
            if at_end(c, j) {
                s
            } else if get(c, j) == '`' as u32 {
                mk_unexpected_error_at(s, "$`", pos(i))
            } else if get(c, j) == '$' as u32 {
                let s = next(s, input(c), j);
                let k = state_pos(&s);
                if !at_end(c, k) && get(c, k) == '`' as u32 {
                    mk_unexpected_error_at(s, "$$`", pos(i))
                } else {
                    s
                }
            } else {
                s
            }
        }
        _ => next(s, input(c), i),
    }
}

/// `blockOpener`: the prefixes that, at the beginning of a line, begin a special block.
pub fn block_opener(c: &ParserContext, s: ParserState) -> ParserState {
    atomic_fn(
        |c, s| {
            let s = eat_spaces(c, s);
            ok(s, |s| {
                let alts = vec![
                    rs(|c, s| {
                        atomic_fn(
                            |c, s| {
                                let s = bullet(c, s);
                                ok(s, |s| ch_fn(' ', c, s))
                            },
                            c,
                            s,
                        )
                    }),
                    rs(|c, s| {
                        atomic_fn(
                            |c, s| {
                                let s = numbering(c, s);
                                ok(s, |s| ch_fn(' ', c, s))
                            },
                            c,
                            s,
                        )
                    }),
                    rs(|c, s| atomic_fn(|c, s| str_fn(": ", c, s), c, s)),
                    rs(|c, s| {
                        atomic_fn(|c, s| at_least_fn(3, |c, s| ch_fn(':', c, s), c, s), c, s)
                    }),
                    rs(|c, s| {
                        atomic_fn(|c, s| at_least_fn(3, |c, s| ch_fn('`', c, s), c, s), c, s)
                    }),
                    rs(|c, s| atomic_fn(|c, s| str_fn("%%%", c, s), c, s)),
                    rs(|c, s| atomic_fn(|c, s| ch_fn('>', c, s), c, s)),
                ];
                alternatives(alts, c, s)
            })
        },
        c,
        s,
    )
}

/// `val`: an argument value, a string literal, an identifier or a number.
pub fn val(c: &ParserContext, s: ParserState) -> ParserState {
    let p = state_pos(&s);
    if at_end(c, p) {
        return mk_eoi_error(s, List::nil());
    }
    let x = get(c, p);
    let i = state_stack_size(&s);
    if x == '"' as u32 {
        let start = s.pos().clone();
        let s = b::str_lit_fn_aux(&start, false, c, next(s, input(c), p));
        mk_node(s, syn("arg_str"), i)
    } else if slean_base::chars::is_id_first(x) || b::is_id_begin_escape(x) {
        let s = b::raw_ident_fn(false, c, s);
        mk_node(s, syn("arg_ident"), i)
    } else if b::is_digit(x) {
        let s = b::number_fn_aux(false, c, s);
        mk_node(s, syn("arg_num"), i)
    } else {
        mk_error(s, "expected identifier, string, or number")
    }
}

/// `skipChFn c`: the character, nothing pushed.
fn skip_ch_fn(x: char, c: &ParserContext, s: ParserState) -> ParserState {
    satisfy(|y| y == x as u32, &x.to_string(), c, s)
}

/// `skipToNewline`.
fn skip_to_newline(c: &ParserContext, s: ParserState) -> ParserState {
    take_until(|x| x == '\n' as u32, c, s)
}

/// `skipRestOfLine`: `skipToNewline >> (eoiFn <|> nl)`.
fn skip_rest_of_line(c: &ParserContext, s: ParserState) -> ParserState {
    let s = skip_to_newline(c, s);
    ok(s, |s| alternatives(vec![rs(b::eoi_fn), rs(nl)], c, s))
}

/// `skipBlock.nonEmptyLine`.
fn non_empty_line(c: &ParserContext, s: ParserState) -> ParserState {
    atomic_fn(
        |c, s| {
            let s = ch_fn('\n', c, s);
            let s = ok(s, |s| {
                take_while(|x| is_whitespace(x) && x != '\n' as u32, c, s)
            });
            let s = ok(s, |s| {
                satisfy(|x| !is_whitespace(x), "non-whitespace", c, s)
            });
            ok(s, |s| skip_to_newline(c, s))
        },
        c,
        s,
    )
}

/// `skipBlock`: the rest of the line, the non-empty lines after it and the newlines after those.
fn skip_block(c: &ParserContext, s: ParserState) -> ParserState {
    let s = skip_to_newline(c, s);
    let s = ok(s, |s| many_fn(non_empty_line, c, s));
    ok(s, |s| take_while(|x| x == '\n' as u32, c, s))
}

/// `recoverBlock p final`: from an error, skips to after one or more blank lines, then `final`.
pub fn recover_block_then(
    p: impl PFn,
    fin: impl Fn(&ParserContext, ParserState) -> ParserState + 'static,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    recover_fn(
        p,
        move |_, _, c, s| {
            let s = ignore(skip_block, c, s);
            ok(s, |s| fin(c, s))
        },
        c,
        s,
    )
}

/// `recoverBlock p`.
fn recover_block(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_block_then(p, skip_fn, c, s)
}

/// The recovered error of `p` recorded where `p` failed, after `skip` (`recover*AtErrPos`).
fn recover_at_err_pos(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    skip: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = p(c, s);
    let Some(msg) = s.error_msg().get().cloned() else {
        return s;
    };
    let err_pos = s.pos().clone();
    let s2 = ignore(skip, c, s.clone().with_error_msg(LOption::none()));
    if has_error(&s2) {
        return s;
    }
    let errs = s
        .recovered_errors()
        .clone()
        .push(Prod::new(err_pos, Prod::new(s2.stx_stack().clone(), msg)));
    s.with_pos(s2.pos().clone())
        .with_error_msg(LOption::none())
        .with_stx_stack(s2.stx_stack().clone())
        .with_recovered_errors(errs)
}

/// `recoverBlockAtErrPos p`.
pub fn recover_block_at_err_pos(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    recover_at_err_pos(p, skip_block, c, s)
}

/// `recoverEolAtErrPos p`.
fn recover_eol_at_err_pos(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    recover_at_err_pos(p, skip_to_newline, c, s)
}

/// `recoverEolWithAtErrPos stxs p`: like `recoverEolAtErrPos`, with `stxs` in place of `p`'s
/// result.
fn recover_eol_with_at_err_pos(
    stxs: Vec<Syntax>,
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = p(c, s);
    let Some(msg) = s.error_msg().get().cloned() else {
        return s;
    };
    let err_pos = s.pos().clone();
    let s2 = ignore(
        skip_to_newline,
        c,
        s.clone().with_error_msg(LOption::none()),
    );
    if has_error(&s2) {
        return s;
    }
    let s2 = stxs.into_iter().fold(shrink_stack(s2, ini_sz), push_syntax);
    let errs = s
        .recovered_errors()
        .clone()
        .push(Prod::new(err_pos, Prod::new(s2.stx_stack().clone(), msg)));
    s2.with_recovered_errors(errs)
}

/// `recoverLine p`: from an error, skips the rest of the line.
fn recover_line(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_fn(p, |_, _, c, s| ignore(skip_rest_of_line, c, s), c, s)
}

/// `recoverWs p`: from an error, skips to a space or newline.
fn recover_ws(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_fn(
        p,
        |_, _, c, s| {
            ignore(
                |c, s| take_until(|x| x == ' ' as u32 || x == '\n' as u32, c, s),
                c,
                s,
            )
        },
        c,
        s,
    )
}

/// `recoverNonSpace p`: from an error, skips to a non-space, `p`'s result dropped.
fn recover_non_space(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_fn(
        p,
        |sz, _, c, s| {
            let s = ignore(|c, s| take_until(|x| x != ' ' as u32, c, s), c, s);
            ok(s, |s| shrink_stack(s, sz))
        },
        c,
        s,
    )
}

/// `recoverEol p`: from an error, skips to the newline.
fn recover_eol(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_fn(p, |_, _, c, s| ignore(skip_to_newline, c, s), c, s)
}

/// `recoverSkip p`: an error recovered where it happened.
fn recover_skip(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_fn(p, |_, _, _, s| s, c, s)
}

/// `recoverHereWith stxs p`: an error recovered at the initial position, with `stxs`.
fn recover_here_with(
    stxs: Vec<Syntax>,
    p: impl PFn,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    recover_fn(
        p,
        move |sz, p0, _, s| {
            stxs.iter()
                .cloned()
                .fold(restore(s, sz, p0.clone()), push_syntax)
        },
        c,
        s,
    )
}

// ---------------------------------------------------------------------------------------------
// Arguments

fn mk_node_at(k: &'static str, ini_sz: usize, s: ParserState) -> ParserState {
    mk_node(s, syn(k), ini_sz)
}

/// `arg.noSpace`.
fn arg_no_space(c: &ParserContext, s: ParserState) -> ParserState {
    let p = state_pos(&s);
    if !at_end(c, p) && get(c, p) == ' ' as u32 {
        mk_error(s, "no space before")
    } else {
        s
    }
}

/// `asStringFn <| strFn str`: the second `asStringFn` takes the first one's atom away and makes it again. (Of a stack that hides more
/// elements than it has, `shrinkStack` takes none away, so there both are left.)
fn str_fn_as_string(str: &str, c: &ParserContext, s: ParserState) -> ParserState {
    as_string_fn(|c, s| str_fn(str, c, s), c, s)
}

/// `arg.flag`: `+name` or `-name`.
fn arg_flag(c: &ParserContext, s: ParserState) -> ParserState {
    let flag = |k: &'static str, sign: &'static str| {
        rs(move |c, s| {
            node_fn(
                syn(k),
                move |c, s| {
                    let s = str_fn_as_string(sign, c, s);
                    let s = ok(s, |s| recover_non_space(arg_no_space, c, s));
                    ok(s, |s| recover_ws(|c, s| b::raw_ident_fn(false, c, s), c, s))
                },
                c,
                s,
            )
        })
    };
    alternatives(vec![flag("flag_on", "+"), flag("flag_off", "-")], c, s)
}

/// `arg.potentiallyNamed iniSz`: an identifier, then `:= val` or nothing.
fn arg_potentially_named(ini_sz: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let s = atomic_fn(|c, s| b::raw_ident_fn(false, c, s), c, s);
    let s = ok(s, |s| eat_spaces(c, s));
    ok(s, |s| {
        let named = rs(move |c, s| {
            let s = atomic_fn(|c, s| str_fn_as_string(":=", c, s), c, s);
            let s = ok(s, |s| eat_spaces(c, s));
            let s = ok(s, |s| val(c, s));
            let s = ok(s, |s| eat_spaces(c, s));
            ok(s, |s| mk_node_at("named_no_paren", ini_sz, s))
        });
        let anon = rs(move |_, s| {
            let s = mk_node_at("arg_ident", ini_sz, s);
            ok(s, |s| mk_node_at("anon", ini_sz, s))
        });
        alternatives(vec![named, anon], c, s)
    })
}

/// `arg.withParens iniSz`: `(name := val)`.
fn arg_with_parens(ini_sz: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let s = atomic_fn(|c, s| str_fn_as_string("(", c, s), c, s);
    let s = ok(s, |s| eat_spaces(c, s));
    let s = ok(s, |s| recover_ws(|c, s| b::raw_ident_fn(false, c, s), c, s));
    let s = ok(s, |s| eat_spaces(c, s));
    let s = ok(s, |s| recover_ws(|c, s| str_fn_as_string(":=", c, s), c, s));
    let s = ok(s, |s| eat_spaces(c, s));
    let s = ok(s, |s| recover_ws(val, c, s));
    let s = ok(s, |s| eat_spaces(c, s));
    let s = ok(s, |s| recover_eol(|c, s| str_fn_as_string(")", c, s), c, s));
    let s = ok(s, |s| eat_spaces(c, s));
    ok(s, |s| mk_node_at("named", ini_sz, s))
}

/// `arg`: an argument to a role, directive, command or code block (named, positional or a flag).
pub fn arg(c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let alts = vec![
        rs(arg_flag),
        rs(move |c, s| arg_with_parens(ini_sz, c, s)),
        rs(move |c, s| arg_potentially_named(ini_sz, c, s)),
        rs(move |c, s| {
            let s = val(c, s);
            ok(s, |s| mk_node_at("anon", ini_sz, s))
        }),
    ];
    alternatives(alts, c, s)
}

/// `nameArgWhitespace multiline`: spaces, or with `some n` spaces and newlines up to column `n`.
fn name_arg_whitespace(multiline: Option<&Nat>, c: &ParserContext, s: ParserState) -> ParserState {
    match multiline {
        None => eat_spaces(c, s),
        Some(n) => {
            let s = take_while(|x| x == ' ' as u32 || x == '\n' as u32, c, s);
            ok(s, |s| guard_min_column(n, c, s))
        }
    }
}

/// `args multiline`: zero or more arguments.
pub fn args(multiline: Option<&Nat>, c: &ParserContext, s: ParserState) -> ParserState {
    let multiline = multiline.cloned();
    b::sep_by_fn(
        true,
        &rs(arg),
        &rs(move |c, s| name_arg_whitespace(multiline.as_ref(), c, s)),
        c,
        s,
    )
}

/// `expectedFn msg p`: an error of `p` at its initial position becomes `expected msg`.
fn expected_fn(
    msg: &str,
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = s.pos().clone();
    let s = p(c, s);
    if has_error(&s) && is_at(&s, &ini_pos) {
        set_error(s, error_expected(List::from_vec(vec![ls(msg)])))
    } else {
        s
    }
}

/// `nameAndArgs multiline`: a name and zero or more arguments.
pub fn name_and_args(multiline: Option<&Nat>, c: &ParserContext, s: ParserState) -> ParserState {
    let s = name_arg_whitespace(multiline, c, s);
    let s = ok(s, |s| {
        expected_fn("identifier", |c, s| b::raw_ident_fn(false, c, s), c, s)
    });
    let s = ok(s, |s| name_arg_whitespace(multiline, c, s));
    ok(s, |s| args(multiline, c, s))
}

// ---------------------------------------------------------------------------------------------
// Inlines

/// `{ allowNewlines }`, the other fields at their defaults.
fn inline_ctxt(allow_newlines: bool) -> InlineCtxt {
    InlineCtxt::mk(
        allow_newlines,
        Nat::small(0),
        LOption::none(),
        LOption::none(),
        false,
    )
}

/// `linebreak ctxt`: a newline that is not a block break.
fn linebreak(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    if !ctxt.allow_newlines() {
        return b::error_fn(ls("Newlines not allowed here"), s);
    }
    node_fn(
        syn("linebreak"),
        |c, s| {
            let s = fake_atom_here("line!", c, s);
            ok(s, |s| {
                node_fn(
                    str_lit_kind(),
                    |c, s| {
                        as_quoted_fn(
                            |c, s| {
                                atomic_fn(
                                    |c, s| {
                                        let s = ch_fn('\n', c, s);
                                        ok(s, |s| {
                                            lookahead_fn(
                                                |c, s| {
                                                    let s = many_fn(|c, s| ch_fn(' ', c, s), c, s);
                                                    ok(s, |s| {
                                                        not_followed_by_fn(
                                                            |c, s| {
                                                                alternatives(
                                                                    vec![
                                                                        rs(|c, s| {
                                                                            ch_fn('\n', c, s)
                                                                        }),
                                                                        rs(block_opener),
                                                                    ],
                                                                    c,
                                                                    s,
                                                                )
                                                            },
                                                            "newline",
                                                            c,
                                                            s,
                                                        )
                                                    })
                                                },
                                                c,
                                                s,
                                            )
                                        })
                                    },
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        )
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `notInLink ctxt`.
fn not_in_link(ctxt: &InlineCtxt, s: ParserState) -> ParserState {
    if ctxt.in_link() {
        mk_error(s, "Already in a link")
    } else {
        s
    }
}

/// `newlineOrUnexpected msg`: a newline, else an error naming the character and `msg`.
fn newline_or_unexpected(msg: &'static str, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        mk_eoi_error(s, List::nil())
    } else if get(c, i) == '\n' as u32 {
        next(s, input(c), i)
    } else {
        let x = ch(get(c, i));
        mk_unexpected_error(
            s,
            ls(&format!("unexpected '{x}'")),
            List::from_vec(vec![ls(msg)]),
            true,
        )
    }
}

/// Emphasis or bold, the two instances of `emphLike`.
#[derive(Clone, Copy)]
enum Emph {
    Emph,
    Bold,
}

impl Emph {
    fn kind(self) -> Name {
        syn(match self {
            Emph::Emph => "emph",
            Emph::Bold => "bold",
        })
    }
    fn char(self) -> char {
        match self {
            Emph::Emph => '_',
            Emph::Bold => '*',
        }
    }
    fn what(self) -> &'static str {
        match self {
            Emph::Emph => "emphasize",
            Emph::Bold => "bold",
        }
    }
    fn plural(self) -> &'static str {
        match self {
            Emph::Emph => "underscores",
            Emph::Bold => "asterisks",
        }
    }
    /// The most delimiters that an opener may have here: more than a text has are as good as `usize::MAX`.
    fn get(self, ctxt: &InlineCtxt) -> Option<&Nat> {
        match self {
            Emph::Emph => ctxt.emph_depth().get(),
            Emph::Bold => ctxt.bold_depth().get(),
        }
    }
    fn set(self, ctxt: &InlineCtxt, depth: usize) -> InlineCtxt {
        let v = LOption::some(Nat::small(depth));
        match self {
            Emph::Emph => ctxt.clone().with_emph_depth(v),
            Emph::Bold => ctxt.clone().with_bold_depth(v),
        }
    }
}

/// `emphLike`'s `opener ctxt`.
fn emph_opener(e: Emph, ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let x = e.char();
    match e.get(ctxt) {
        None => many1_fn(
            move |c, s| satisfy(|y| y == x as u32, &format!("any number of {x}s"), c, s),
            c,
            s,
        ),
        Some(d) if *d <= Nat::small(1) => mk_error(s, &format!("Can't {} here", e.what())),
        Some(d) => at_most_fn(
            d.sub(&Nat::small(1)).cut(),
            move |c, s| satisfy(|y| y == x as u32, &x.to_string(), c, s),
            &format!("at most {d} {}", e.plural()),
            c,
            s,
        ),
    }
}

/// `emphLike`'s `noSpaceBefore`.
fn no_space_before(x: char, c: &ParserContext, s: ParserState) -> ParserState {
    let p = state_pos(&s);
    if p == 0 {
        return s;
    }
    if is_whitespace(get(c, input_prev(input(c), p))) {
        mk_error(s, &format!("'{x}' without preceding space"))
    } else {
        s
    }
}

/// `emphLike name char what plural getter setter ctxt`.
fn emph_like(e: Emph, ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        e.kind(),
        move |c, s| {
            let col = current_column(c, &s);
            let ctxt2 = ctxt.clone();
            let s = atomic_fn(
                move |c, s| {
                    let ctxt3 = ctxt2.clone();
                    as_string_fn(
                        move |c, s| {
                            let ctxt4 = ctxt3.clone();
                            let s = as_string_fn(move |c, s| emph_opener(e, &ctxt4, c, s), c, s);
                            ok(s, |s| {
                                not_followed_by_fn(
                                    |c, s| {
                                        alternatives(
                                            vec![
                                                rs(|c, s| ch_fn(' ', c, s)),
                                                rs(|c, s| ch_fn('\n', c, s)),
                                            ],
                                            c,
                                            s,
                                        )
                                    },
                                    "space or newline after opener",
                                    c,
                                    s,
                                )
                            })
                        },
                        c,
                        s,
                    )
                },
                c,
                s,
            );
            let ctxt = ctxt.clone();
            ok(s, move |s| {
                recover_skip(
                    move |c, s| {
                        // (delimiters that were read: no more than the text has)
                        let text = input(c).input_string().as_bytes();
                        let count = current_column(c, &s).sub(&col).cut().min(text.len());
                        let inner = e.set(&ctxt, count);
                        let s = many_fn(move |c, s| inline(&inner, c, s), c, s);
                        let x = e.char();
                        ok(s, |s| {
                            as_string_fn(
                                move |c, s| {
                                    atomic_fn(
                                        move |c, s| {
                                            let s = no_space_before(x, c, s);
                                            let tok: String =
                                                std::iter::repeat_n(x, count).collect();
                                            ok(s, |s| {
                                                rep_fn(
                                                    count,
                                                    move |c, s| {
                                                        satisfy(
                                                            |y| y == x as u32,
                                                            &format!("'{tok}'"),
                                                            c,
                                                            s,
                                                        )
                                                    },
                                                    c,
                                                    s,
                                                )
                                            })
                                        },
                                        c,
                                        s,
                                    )
                                },
                                c,
                                s,
                            )
                        })
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `emph ctxt`: a matched pair of one or more `_`.
pub fn emph(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    emph_like(Emph::Emph, ctxt, c, s)
}

/// `bold ctxt`: a matched pair of one or more `*`.
pub fn bold(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    emph_like(Emph::Bold, ctxt, c, s)
}

/// `code.codeContentsFn maxCount`: a run of fewer backticks than the delimiters, or another
/// character.
fn code_contents_fn(max_count: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let run_ = rs(move |c, s| {
        atomic_fn(
            move |c, s| {
                as_string_fn(
                    move |c, s| {
                        let s = satisfy(
                            |y| max_count > 0 && y == '`' as u32,
                            "unexpected character",
                            c,
                            s,
                        );
                        ok(s, |s| {
                            at_most_fn(
                                max_count.saturating_sub(1),
                                |c, s| ch_fn('`', c, s),
                                &format!("at most {max_count} backticks"),
                                c,
                                s,
                            )
                        })
                    },
                    c,
                    s,
                )
            },
            c,
            s,
        )
    });
    let other = rs(|c, s| {
        satisfy(
            |y| y != '`' as u32,
            "expected character other than backtick ('`')",
            c,
            s,
        )
    });
    alternatives(vec![run_, other], c, s)
}

/// The place one byte before `p`.
fn pos_before(p: &PosRaw) -> PosRaw {
    PosRaw::mk(p.byte_idx().sub(&Nat::small(1)))
}

/// `code.normFn`: a quoted code string that begins and ends with a space and is not all spaces
/// loses one space at each end (its source information shrinks with it).
fn code_norm_fn(s: ParserState) -> ParserState {
    let top = stack_back(s.stx_stack());
    let SyntaxView::Atom { info, val } = top.view() else {
        return s;
    };
    let v = val.as_str();
    if !(v.starts_with("\" ") && v.ends_with(" \"")) || v.len() < 4 {
        return s;
    }
    let core = &v[2..v.len() - 2];
    if !core.chars().any(|x| x != ' ') {
        return s;
    }
    let new_val = format!("\"{core}\"");
    let info = match info.view() {
        SourceInfoView::None => SourceInfo::none(),
        SourceInfoView::Synthetic {
            pos: start,
            end_pos: stop,
            canonical,
        } => SourceInfo::synthetic(pos_add(start, 1), pos_before(stop), canonical),
        SourceInfoView::Original {
            leading,
            pos: start,
            trailing,
            end_pos: stop,
        } => {
            let leading = leading
                .clone()
                .with_stop_pos(pos_add(leading.stop_pos(), 1));
            let trailing = trailing
                .clone()
                .with_start_pos(pos_before(trailing.start_pos()));
            SourceInfo::original(leading, pos_add(start, 1), trailing, pos_before(stop))
        }
    };
    push_syntax(pop_syntax(s), Syntax::atom(info, ls(&new_val)))
}

/// `code.closer count`: `count` backticks not followed by another.
fn code_closer(count: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let ticks: String = std::iter::repeat_n('`', count).collect();
    let msg = format!("expected '{ticks}' to close inline code");
    let s = as_string_fn(
        move |c, s| {
            let msg = msg.clone();
            atomic_fn(
                move |c, s| {
                    let msg = msg.clone();
                    rep_fn(
                        count,
                        move |c, s| satisfy_fn_prime(|y| y == '`' as u32, &msg, c, s),
                        c,
                        s,
                    )
                },
                c,
                s,
            )
        },
        c,
        s,
    );
    ok(s, |s| {
        not_followed_by_fn(
            |c, s| satisfy(|y| y == '`' as u32, "`", c, s),
            "backtick",
            c,
            s,
        )
    })
}

/// `code.recoverCode p`: from an error, the rest of the line as the code and a missing closer.
fn recover_code(p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_fn(
        p,
        |sz, p0, c, s| {
            let s = restore(s, sz, p0.clone());
            atomic_fn(
                |c, s| {
                    let s = node_fn(
                        str_lit_kind(),
                        |c, s| as_quoted_fn(|c, s| take_while(|x| x != '\n' as u32, c, s), c, s),
                        c,
                        s,
                    );
                    let s = ok(s, |s| {
                        ignore(
                            |c, s| {
                                alternatives(
                                    vec![rs(|c, s| ch_fn('\n', c, s)), rs(b::eoi_fn)],
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        )
                    });
                    ok(s, push_missing)
                },
                c,
                s,
            )
        },
        c,
        s,
    )
}

/// `code`: inline code, delimited by a run of backticks.
pub fn code(c: &ParserContext, s: ParserState) -> ParserState {
    node_fn(
        syn("code"),
        |c, s| {
            let col = current_column(c, &s);
            let s = atomic_fn(
                |c, s| {
                    as_string_fn(
                        |c, s| {
                            many1_fn(
                                |c, s| {
                                    satisfy(|y| y == '`' as u32, "any number of backticks", c, s)
                                },
                                c,
                                s,
                            )
                        },
                        c,
                        s,
                    )
                },
                c,
                s,
            );
            ok(s, move |s| {
                atomic_fn(
                    move |c, s| {
                        // (delimiters that were read: no more than the text has)
                        let text = input(c).input_string().as_bytes();
                        let count = current_column(c, &s).sub(&col).cut().min(text.len());
                        recover_code(
                            move |c, s| {
                                let s = node_fn(
                                    str_lit_kind(),
                                    move |c, s| {
                                        let s = as_quoted_fn(
                                            move |c, s| {
                                                many1_fn(
                                                    move |c, s| {
                                                        code_contents_fn(
                                                            count.saturating_sub(1),
                                                            c,
                                                            s,
                                                        )
                                                    },
                                                    c,
                                                    s,
                                                )
                                            },
                                            c,
                                            s,
                                        );
                                        ok(s, code_norm_fn)
                                    },
                                    c,
                                    s,
                                );
                                ok(s, |s| code_closer(count, c, s))
                            },
                            c,
                            s,
                        )
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `math`: `$$` or `$` before inline code.
pub fn math(c: &ParserContext, s: ParserState) -> ParserState {
    let display = rs(|c, s| {
        atomic_fn(
            |c, s| {
                node_fn(
                    syn("display_math"),
                    |c, s| {
                        let s = str_fn("$$", c, s);
                        ok(s, |s| code(c, s))
                    },
                    c,
                    s,
                )
            },
            c,
            s,
        )
    });
    let inline_ = rs(|c, s| {
        atomic_fn(
            |c, s| {
                node_fn(
                    syn("inline_math"),
                    |c, s| {
                        let s = str_fn("$", c, s);
                        ok(s, |s| code(c, s))
                    },
                    c,
                    s,
                )
            },
            c,
            s,
        )
    });
    alternatives(vec![display, inline_], c, s)
}

/// `text`: a prefix of a line of text, up to a text-mode special character.
pub fn text(c: &ParserContext, s: ParserState) -> ParserState {
    node_fn(
        syn("text"),
        |c, s| {
            node_fn(
                str_lit_kind(),
                |c, s| {
                    as_string_fn_with(
                        |c, s| many1_fn(inline_text_char, c, s),
                        true,
                        &|x| unescape_str(&x),
                        c,
                        s,
                    )
                },
                c,
                s,
            )
        },
        c,
        s,
    )
}

/// `link ctxt`.
pub fn link(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("link"),
        move |c, s| {
            let ctxt2 = ctxt.clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = not_in_link(&ctxt2, s);
                    let s = ok(s, |s| str_fn("[", c, s));
                    ok(s, |s| {
                        not_followed_by_fn(|c, s| ch_fn('^', c, s), "'^'", c, s)
                    })
                },
                c,
                s,
            );
            let inner = ctxt.clone().with_in_link(true);
            ok(s, move |s| {
                recover_eol(
                    move |c, s| {
                        let inner = inner.clone();
                        let s = many1_fn(move |c, s| inline(&inner, c, s), c, s);
                        let s = ok(s, |s| str_fn("]", c, s));
                        ok(s, |s| link_target(c, s))
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `footnote ctxt`.
pub fn footnote(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("footnote"),
        move |c, s| {
            let ctxt2 = ctxt.clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = not_in_link(&ctxt2, s);
                    ok(s, |s| str_fn("[^", c, s))
                },
                c,
                s,
            );
            ok(s, |s| {
                recover_line(
                    |c, s| {
                        let s = node_fn(
                            str_lit_kind(),
                            |c, s| {
                                as_quoted_fn(
                                    |c, s| {
                                        many1_fn(
                                            |c, s| {
                                                satisfy_esc_fn(
                                                    |x| x != ']' as u32 && x != '\n' as u32,
                                                    "other than ']' or newline",
                                                    c,
                                                    s,
                                                )
                                            },
                                            c,
                                            s,
                                        )
                                    },
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        );
                        ok(s, |s| str_fn("]", c, s))
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `linkTarget.ref` or `linkTarget.url`: `open`, the text up to `close` (`what` when empty),
/// `close`.
fn link_target_part(
    k: &'static str,
    open: &'static str,
    close: &'static str,
    what: &'static str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let stop = close.chars().next().expect("a closer") as u32;
    node_fn(
        syn(k),
        move |c, s| {
            let s = atomic_fn(move |c, s| str_fn(open, c, s), c, s);
            ok(s, |s| {
                recover_eol(
                    move |c, s| {
                        let s = node_fn(
                            str_lit_kind(),
                            move |c, s| {
                                as_quoted_fn(
                                    move |c, s| {
                                        let s = expected_fn(
                                            what,
                                            move |c, s| {
                                                satisfy_esc_fn(
                                                    |x| x != stop && x != '\n' as u32,
                                                    "unexpected character",
                                                    c,
                                                    s,
                                                )
                                            },
                                            c,
                                            s,
                                        );
                                        ok(s, |s| {
                                            take_until_esc_fn(
                                                |x| x == stop || x == '\n' as u32,
                                                c,
                                                s,
                                            )
                                        })
                                    },
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        );
                        ok(s, |s| str_fn(close, c, s))
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `linkTarget`: `[ref]` or `(url)`.
fn link_target(c: &ParserContext, s: ParserState) -> ParserState {
    let s = alternatives(
        vec![
            rs(|c, s| link_target_part("ref", "[", "]", "reference name", c, s)),
            rs(|c, s| link_target_part("url", "(", ")", "URL", c, s)),
        ],
        c,
        s,
    );
    match s.error_msg().get().cloned() {
        Some(e) if has_error(&s) => set_error(
            s,
            Error::mk(
                e.unexpected_tk().clone(),
                e.unexpected().clone(),
                List::from_vec(vec![ls(
                    "link target '(url)' or '[ref]' (use '\\[' for a literal '[')",
                )]),
            ),
        ),
        _ => s,
    }
}

/// `image`: `![alt]` then a link target.
pub fn image(c: &ParserContext, s: ParserState) -> ParserState {
    node_fn(
        syn("image"),
        |c, s| {
            let s = atomic_fn(|c, s| str_fn("![", c, s), c, s);
            ok(s, |s| {
                recover_skip(
                    |c, s| {
                        let s = node_fn(
                            str_lit_kind(),
                            |c, s| {
                                as_quoted_fn(
                                    |c, s| {
                                        take_until_esc_fn(
                                            |x| x == ']' as u32 || x == '\n' as u32,
                                            c,
                                            s,
                                        )
                                    },
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        );
                        let s = ok(s, |s| str_fn("]", c, s));
                        ok(s, |s| link_target(c, s))
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

const ROLE_CLOSE_MSG: &str =
    "positional argument, named argument, flag, or '}' (use '\\{' for a literal '{')";

/// `role.intro`: `{name args}`.
fn role_intro(c: &ParserContext, s: ParserState) -> ParserState {
    let s = atomic_fn(|c, s| ch_fn('{', c, s), c, s);
    ok(s, |s| {
        recover_block_at_err_pos(
            |c, s| {
                let s = eat_spaces(c, s);
                let s = ok(s, |s| name_and_args(None, c, s));
                let s = ok(s, |s| eat_spaces(c, s));
                ok(s, |s| {
                    b::raw_fn(
                        &rs(|c, s| {
                            let i = state_pos(&s);
                            if at_end(c, i) {
                                mk_eoi_error(s, List::from_vec(vec![ls(ROLE_CLOSE_MSG)]))
                            } else if get(c, i) == '}' as u32 {
                                next(s, input(c), i)
                            } else {
                                let x = ch(get(c, i));
                                mk_unexpected_error(
                                    s,
                                    ls(&format!("unexpected '{x}'")),
                                    List::from_vec(vec![ls(ROLE_CLOSE_MSG)]),
                                    true,
                                )
                            }
                        }),
                        false,
                        c,
                        s,
                    )
                })
            },
            c,
            s,
        )
    })
}

/// `role ctxt`: `{name args}[inlines]`, or `{name args}` before one delimited inline.
pub fn role(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("role"),
        move |c, s| {
            let s = role_intro(c, s);
            let (ctxt1, ctxt2) = (ctxt.clone(), ctxt.clone());
            ok(s, move |s| {
                let bracketed = rs(move |c, s| {
                    let s = atomic_fn(|c, s| ch_fn('[', c, s), c, s);
                    let ctxt1 = ctxt1.clone();
                    ok(s, move |s| {
                        recover_block(
                            move |c, s| {
                                let ctxt1 = ctxt1.clone();
                                let s = many_fn(move |c, s| inline(&ctxt1, c, s), c, s);
                                ok(s, |s| ch_fn(']', c, s))
                            },
                            c,
                            s,
                        )
                    })
                });
                let non_bracketed = rs(move |c, s| {
                    let ctxt2 = ctxt2.clone();
                    atomic_fn(
                        move |c, s| {
                            let s = push_syntax(s, Syntax::atom(SourceInfo::none(), ls("[")));
                            let ctxt2 = ctxt2.clone();
                            let s = node_fn(
                                b::null_kind(),
                                move |c, s| delimited_inline(&ctxt2, c, s),
                                c,
                                s,
                            );
                            push_syntax(s, Syntax::atom(SourceInfo::none(), ls("]")))
                        },
                        c,
                        s,
                    )
                });
                alternatives(vec![bracketed, non_bracketed], c, s)
            })
        },
        c,
        s,
    )
}

/// `delimitedInline ctxt`: an inline with well-defined start and stop characters.
pub fn delimited_inline(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let k = |f: fn(&InlineCtxt, &ParserContext, ParserState) -> ParserState| {
        let ctxt = ctxt.clone();
        move |c: &ParserContext, s| f(&ctxt, c, s)
    };
    let (e, bo, ro, li, fo) = (k(emph), k(bold), k(role), k(link), k(footnote));
    let alts = vec![
        rs(move |c, s| expected_fn("'_'", &e, c, s)),
        rs(move |c, s| expected_fn("'*'", &bo, c, s)),
        rs(|c, s| expected_fn("'`'", code, c, s)),
        rs(math),
        rs(move |c, s| expected_fn("'{'", &ro, c, s)),
        rs(image),
        rs(li),
        rs(fo),
    ];
    alternatives(alts, c, s)
}

/// `inline ctxt`: any inline element.
pub fn inline(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let (c1, c2) = (ctxt.clone(), ctxt.clone());
    let alts = vec![
        rs(text),
        rs(move |c, s| expected_fn("newline", |c, s| linebreak(&c1, c, s), c, s)),
        rs(move |c, s| delimited_inline(&c2, c, s)),
    ];
    alternatives(alts, c, s)
}

/// `textLine allowNewlines`: one or more inline elements.
fn text_line(allow_newlines: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = inline_ctxt(allow_newlines);
    many1_fn(move |c, s| inline(&ctxt, c, s), c, s)
}

// ---------------------------------------------------------------------------------------------
// Blocks

/// The smallest character boundary of `s` at or after byte `p` (`String.posGE`).
fn pos_ge(s: &str, p: usize) -> usize {
    let mut p = p.min(s.len());
    while !s.is_char_boundary(p) {
        p += 1;
    }
    p
}

/// The place `p` in `src`, its end the last one; `None` past it.
fn place_in(src: &str, p: &PosRaw) -> Option<usize> {
    p.byte_idx().to_small().filter(|&p| p <= src.len())
}

/// `minContentIndent text startPos endPos init`: the least column of a non-empty line after the
/// first in the range.
pub fn min_content_indent(text: &FileMap, start: &PosRaw, end: &PosRaw, init: Nat) -> Nat {
    let src = text.source().clone();
    let src = src.as_str();
    let mut result = init;
    let mut this_line_col = 0usize;
    if let Some(end) = place_in(src, end) {
        let end = pos_ge(src, end);
        if let Some(start) = place_in(src, start) {
            let mut i = pos_ge(src, start);
            let mut after_newline = false;
            while i < src.len() {
                let x = src[i..].chars().next().unwrap_or('\0');
                i += x.len_utf8();
                if i > end {
                    break;
                }
                if x == '\n' {
                    after_newline = true;
                    this_line_col = 0;
                } else if after_newline && x != ' ' {
                    result = result.min(Nat::small(this_line_col));
                    after_newline = false;
                } else {
                    this_line_col += 1;
                }
            }
        }
    }
    result
}

/// `BlockCtxt.forDocString text startPos endPos`: the opening `/--` or `/-!` is the 3 bytes before
/// `startPos`.
pub fn block_ctxt_for_doc_string(text: &FileMap, start: &PosRaw, end: &PosRaw) -> BlockCtxt {
    let open = PosRaw::mk(start.byte_idx().sub(&Nat::small(3)));
    // (a position past the text's lines has the distance to the last one for its column, however large)
    let open_col = to_position(text, &open).column().clone();
    let close_col = to_position(text, end).column().clone();
    let base = min_content_indent(text, start, end, open_col.min(close_col));
    let position = to_position(text, start);
    let from_the_start = *position.column() <= base;
    let mk = |doc_start: Position| {
        BlockCtxt::mk(Nat::small(0), LOption::none(), List::nil(), doc_start, base)
    };
    if from_the_start {
        mk(Position::mk(Nat::small(1), Nat::small(0)))
    } else {
        let src = text.source().clone();
        let src = src.as_str();
        let p = if let Some(start) = place_in(src, start) {
            let mut p = pos_ge(src, start);
            while p < src.len() && src.as_bytes()[p] == b' ' {
                p += 1;
            }
            p
        } else {
            src.len()
        };
        mk(to_position(text, &pos(p)))
    }
}

/// `{}`: the default block context.
pub fn block_ctxt_default() -> BlockCtxt {
    BlockCtxt::mk(
        Nat::small(0),
        LOption::none(),
        List::nil(),
        Position::mk(Nat::small(1), Nat::small(0)),
        Nat::small(0),
    )
}

/// Whether `p` is at the block's base column or the document's start (`bol`'s check).
fn position_ok(ctxt: &BlockCtxt, position: &Position) -> bool {
    let start = ctxt.doc_start_position();
    position.column() <= ctxt.base_column()
        || (position.line() == start.line() && position.column() <= start.column())
}

/// `bol ctxt`: fails unless at the base column or the document's start.
fn bol(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let position = to_position(input(c).file_map(), s.pos());
    if position_ok(ctxt, &position) {
        s
    } else {
        let msg = format!(
            "beginning of line at ⟨{}, {}⟩",
            position.line(),
            position.column()
        );
        let at = s.pos().clone();
        mk_error_at(s, &msg, at, None)
    }
}

/// `bolThen ctxt p description`.
fn bol_then(
    ctxt: &BlockCtxt,
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    description: &str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let position = to_position(input(c).file_map(), s.pos());
    if position_ok(ctxt, &position) {
        let s = p(c, s);
        if has_error(&s) {
            let q = s.pos().clone();
            mk_error_at(s, description, q, None)
        } else {
            s
        }
    } else {
        let q = s.pos().clone();
        mk_error_at(s, description, q, None)
    }
}

/// `metadataBlock`'s opener and closer: `%%%` at the beginning of a line.
fn percents_line(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    bol_then(
        ctxt,
        |c, s| {
            let s = eat_spaces(c, s);
            ok(s, |s| str_fn("%%%", c, s))
        },
        "%%% (at line beginning)",
        c,
        s,
    )
}

/// `metadataBlock ctxt`: a structure instance's fields between `%%%` lines.
pub fn metadata_block(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("metadata_block"),
        move |c, s| {
            let ctxt1 = ctxt.clone();
            let s = atomic_fn(move |c, s| percents_line(&ctxt1, c, s), c, s);
            let s = ok(s, |s| eat_spaces(c, s));
            let s = ok(s, |s| ignore(|c, s| ch_fn('\n', c, s), c, s));
            let s = ok(s, |s| {
                let contents = super::doc_parser_rest::metadata_contents();
                super::doc_parser_rest::with_percents(contents.r#fn().clone(), c.clone(), s)
            });
            let s = ok(s, |s| percents_line(&ctxt, c, s));
            let s = ok(s, |s| eat_spaces(c, s));
            ok(s, |s| {
                ignore(
                    |c, s| alternatives(vec![rs(|c, s| ch_fn('\n', c, s)), rs(b::eoi_fn)], c, s),
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `onlyBlockOpeners >> takeWhileFn (· == ' ') >> guardMinColumn ctxt.minIndent`.
fn openers_then_indent(min: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    let s = only_block_openers(c, s);
    let s = ok(s, |s| eat_spaces(c, s));
    ok(s, |s| guard_min_column(min, c, s))
}

/// `lookaheadOrderedListIndicator ctxt p`: at an ordered list indicator, `p` of its type, from the
/// indicator's number with that number's literal pushed.
pub fn lookahead_ordered_list_indicator(
    ctxt: &BlockCtxt,
    p: impl FnOnce(OrderedListType, Nat, &ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = s.pos().clone();
    let ini_sz = state_stack_size(&s);
    let s = openers_then_indent(ctxt.min_indent(), c, s);
    if has_error(&s) {
        return shrink_stack(s.with_pos(ini_pos), ini_sz);
    }
    let num_pos = s.pos().clone();
    let s = ignore(
        |c, s| b::take_while1_fn(CharPred::Rust(b::is_digit), &ls("digits"), c, s),
        c,
        s,
    );
    if has_error(&s) {
        return shrink_stack(s.with_pos(ini_pos), ini_sz);
    }
    let digits = input_extract(input(c), &num_pos, s.pos());
    let Some(n) = digits_to_nat(digits.as_str()) else {
        let s = mk_error(s, &format!("digits, got '{}'", digits.as_str()));
        return s.with_pos(ini_pos);
    };
    let (i, num_end) = (state_pos(&s), s.pos().clone());
    if at_end(c, i) {
        return mk_eoi_error(s, List::nil()).with_pos(ini_pos);
    }
    let (s, ty) = match ch(get(c, i)) {
        '.' => (next(s, input(c), i), Some(OrderedListType::NumDot)),
        ')' => (next(s, input(c), i), Some(OrderedListType::ParenAfter)),
        other => (
            set_error(
                s,
                Error::mk(
                    Syntax::missing(),
                    ls(&format!("unexpected '{other}'")),
                    List::from_vec(vec![ls("'.'"), ls("')'")]),
                ),
            ),
            None,
        ),
    };
    let Some(ty) = ty else {
        return s.with_pos(ini_pos);
    };
    let s = space_or_newline(c, s);
    if has_error(&s) {
        return s.with_pos(ini_pos);
    }
    let info = original_at(c, &num_pos, &num_end);
    let num = Syntax::node(
        SourceInfo::none(),
        num_lit_kind(),
        LArray::from_vec(vec![Syntax::atom(info, digits)]),
    );
    p(
        ty,
        n,
        c,
        push_syntax(shrink_stack(s, ini_sz).with_pos(num_pos), num),
    )
}

/// `String.toNat?` of a run of ASCII digits.
fn digits_to_nat(digits: &str) -> Option<Nat> {
    Nat::from_decimal(digits.as_bytes())
}

/// `lookaheadUnorderedListIndicator ctxt p`: at an unordered list indicator, `p` of its type, from
/// the indicator.
pub fn lookahead_unordered_list_indicator(
    ctxt: &BlockCtxt,
    p: impl FnOnce(UnorderedListType, &ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = s.pos().clone();
    let ini_sz = state_stack_size(&s);
    let s = openers_then_indent(ctxt.min_indent(), c, s);
    let (at, bullet_pos) = (state_pos(&s), s.pos().clone());
    if has_error(&s) {
        return shrink_stack(s.with_pos(ini_pos), ini_sz);
    }
    if at_end(c, at) {
        return shrink_stack(mk_eoi_error(s, List::nil()).with_pos(ini_pos), ini_sz);
    }
    let (s, ty) = match ch(get(c, at)) {
        '*' => (next(s, input(c), at), UnorderedListType::Asterisk),
        '-' => (next(s, input(c), at), UnorderedListType::Dash),
        '+' => (next(s, input(c), at), UnorderedListType::Plus),
        other => (
            set_error(
                s,
                Error::mk(
                    Syntax::missing(),
                    ls(&format!("'{other}'")),
                    List::from_vec(vec![ls("*"), ls("-"), ls("+")]),
                ),
            ),
            UnorderedListType::Plus,
        ),
    };
    if has_error(&s) {
        return s.with_pos(ini_pos);
    }
    let s = space_or_newline(c, s);
    if has_error(&s) {
        return s.with_pos(ini_pos);
    }
    p(ty, c, shrink_stack(s, ini_sz).with_pos(bullet_pos))
}

/// `skipUntilDedent indent`: the rest of the line and the lines indented at least `indent`.
fn skip_until_dedent(indent: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    let s = skip_rest_of_line(c, s);
    let indent = indent.clone();
    ok(s, |s| {
        many_fn(
            move |c, s| {
                let s = ch_fn(' ', c, s);
                let s = ok(s, |s| eat_spaces(c, s));
                let s = ok(s, |s| {
                    guard_column(|x| *x >= indent, &format!("indentation at {indent}"), c, s)
                });
                ok(s, |s| skip_rest_of_line(c, s))
            },
            c,
            s,
        )
    })
}

/// `recoverUnindent indent p`: from an error, skips until the indentation drops below `indent`.
fn recover_unindent(indent: Nat, p: impl PFn, c: &ParserContext, s: ParserState) -> ParserState {
    recover_fn(
        p,
        move |_, _, c, s| ignore(|c, s| skip_until_dedent(&indent, c, s), c, s),
        c,
        s,
    )
}

/// `blockSep`: blank lines and the end of the input, discarded.
fn block_sep(c: &ParserContext, s: ParserState) -> ParserState {
    ignore(
        |c, s| {
            let s = many_fn(blank_line, c, s);
            ok(s, |s| optional_fn(end_line, c, s))
        },
        c,
        s,
    )
}

fn with_min_indent(ctxt: &BlockCtxt, n: Nat) -> BlockCtxt {
    ctxt.clone().with_min_indent(n)
}

/// `listItem ctxt`: an item of the innermost list of `ctxt.inLists`.
pub fn list_item(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("li"),
        move |c, s| {
            let s = match ctxt.in_lists().iter().next() {
                None => mk_error(s, "not in a list"),
                Some(l) => {
                    let col = l.indentation().clone();
                    let ty = l.r#type().clone();
                    atomic_fn(
                        move |c, s| {
                            let s = eat_spaces(c, s);
                            let s = ok(s, |s| {
                                guard_column(|x| *x == col, &format!("indentation at {col}"), c, s)
                            });
                            let s = ok(s, |s| match ty.view() {
                                SumView::Inl { val } => ordered_list_indicator(val.get(), c, s),
                                SumView::Inr { val } => unordered_list_indicator(val.get(), c, s),
                            });
                            ok(s, |s| {
                                ignore(|c, s| lookahead_fn(space_or_newline, c, s), c, s)
                            })
                        },
                        c,
                        s,
                    )
                }
            };
            ok(s, |s| {
                let col = current_column(c, &s);
                let s = ignore(|c, s| many_fn(space_or_newline, c, s), c, s);
                ok(s, |s| blocks1(&with_min_indent(&ctxt, col), c, s))
            })
        },
        c,
        s,
    )
}

/// `descItem ctxt`: `: term` then its description, blocks indented at least as the term.
pub fn desc_item(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("desc"),
        move |c, s| {
            let min = ctxt.min_indent().clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = eat_spaces(c, s);
                    let s = ok(s, |s| {
                        guard_column(|x| *x == min, &format!("indentation at {min}"), c, s)
                    });
                    let s = ok(s, |s| as_string_fn(|c, s| ch_fn(':', c, s), c, s));
                    ok(s, |s| {
                        ignore(|c, s| lookahead_fn(|c, s| ch_fn(' ', c, s), c, s), c, s)
                    })
                },
                c,
                s,
            );
            ok(s, |s| {
                let col = current_column(c, &s);
                let s = text_line(true, c, s);
                let s = ok(s, |s| ignore(|c, s| many_fn(blank_line, c, s), c, s));
                let s = ok(s, |s| fake_atom("=>", SourceInfo::none(), s));
                let s = ok(s, |s| eat_spaces(c, s));
                let inner = with_min_indent(&ctxt, col.clone());
                let s = ok(s, |s| {
                    recover_skip(
                        move |c, s| {
                            let s = guard_column(
                                |x| *x >= col,
                                &format!("indentation at least {col}"),
                                c,
                                s,
                            );
                            ok(s, |s| blocks1(&inner, c, s))
                        },
                        c,
                        s,
                    )
                });
                ok(s, |s| ignore(|c, s| many_fn(blank_line, c, s), c, s))
            })
        },
        c,
        s,
    )
}

/// `blockquote ctxt`: `>` then blocks.
pub fn blockquote(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    atomic_fn(
        move |c, s| {
            let ctxt = ctxt.clone();
            node_fn(
                syn("blockquote"),
                move |c, s| {
                    let s = eat_spaces(c, s);
                    let s = ok(s, |s| guard_min_column(ctxt.min_indent(), c, s));
                    let s = ok(s, |s| ch_fn('>', c, s));
                    ok(s, |s| {
                        let col = current_column(c, &s);
                        blocks(&with_min_indent(&ctxt, col), c, s)
                    })
                },
                c,
                s,
            )
        },
        c,
        s,
    )
}

/// The items of a list at column `col`.
fn list_items(
    ctxt: &BlockCtxt,
    col: Nat,
    ty: Sum<lean_types::Boxed<OrderedListType>, lean_types::Boxed<UnorderedListType>>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let min = col.add(&Nat::small(1));
    let in_list = InList::mk(col, ty);
    let inner = ctxt
        .clone()
        .with_min_indent(min)
        .with_in_lists(List::cons(in_list, ctxt.in_lists().clone()));
    many1_fn(move |c, s| list_item(&inner, c, s), c, s)
}

/// `unorderedList ctxt`.
pub fn unordered_list(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("ul"),
        move |c, s| {
            lookahead_unordered_list_indicator(
                &ctxt.clone(),
                |ty, c, s| {
                    let col = current_column(c, &s);
                    let s = fake_atom_here("ul{", c, s);
                    let s = ok(s, |s| {
                        list_items(&ctxt, col, Sum::inr(lean_types::Boxed::new(ty)), c, s)
                    });
                    ok(s, |s| fake_atom_here("}", c, s))
                },
                c,
                s,
            )
        },
        c,
        s,
    )
}

/// `orderedList ctxt`.
pub fn ordered_list(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("ol"),
        move |c, s| {
            let s = fake_atom_here("ol(", c, s);
            ok(s, |s| {
                lookahead_ordered_list_indicator(
                    &ctxt.clone(),
                    |ty, _start, c, s| {
                        let col = current_column(c, &s);
                        let s = fake_atom_here(")", c, s);
                        let s = ok(s, |s| fake_atom_here("{", c, s));
                        let s = ok(s, |s| {
                            list_items(&ctxt, col, Sum::inl(lean_types::Boxed::new(ty)), c, s)
                        });
                        ok(s, |s| fake_atom_here("}", c, s))
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `definitionList ctxt`.
pub fn definition_list(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("dl"),
        move |c, s| {
            let min = ctxt.min_indent().clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = only_block_openers(c, s);
                    let s = ok(s, |s| eat_spaces(c, s));
                    let s = ok(s, |s| {
                        ignore(
                            |c, s| {
                                lookahead_fn(
                                    |c, s| {
                                        let s = ch_fn(':', c, s);
                                        ok(s, |s| ch_fn(' ', c, s))
                                    },
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        )
                    });
                    ok(s, |s| guard_min_column(&min, c, s))
                },
                c,
                s,
            );
            let s = ok(s, |s| fake_atom_here("dl{", c, s));
            let s = ok(s, |s| {
                let col = current_column(c, &s);
                let inner = with_min_indent(&ctxt, col);
                many1_fn(move |c, s| desc_item(&inner, c, s), c, s)
            });
            ok(s, |s| fake_atom_here("}", c, s))
        },
        c,
        s,
    )
}

/// `para ctxt`: a sequence of otherwise-undecorated inlines.
pub fn para(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let min = ctxt.min_indent().clone();
    node_fn(
        syn("para"),
        move |c, s| {
            let s = atomic_fn(
                move |c, s| {
                    let s = eat_spaces(c, s);
                    let s = ok(s, |s| {
                        not_followed_by_fn(block_opener, "block opener", c, s)
                    });
                    ok(s, |s| {
                        guard_column(
                            |x| *x >= min,
                            &format!("paragraph indented at least {min}"),
                            c,
                            s,
                        )
                    })
                },
                c,
                s,
            );
            let s = ok(s, |s| fake_atom_here("para{", c, s));
            let s = ok(s, |s| text_line(true, c, s));
            ok(s, |s| fake_atom_here("}", c, s))
        },
        c,
        s,
    )
}

/// `header ctxt`: `#`s at the base column, then a line of text.
pub fn header(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("header"),
        move |c, s| {
            let s = guard_min_column(ctxt.min_indent(), c, s);
            let ctxt1 = ctxt.clone();
            let s = ok(s, |s| {
                atomic_fn(
                    move |c, s| {
                        let s = bol(&ctxt1, c, s);
                        let s = ok(s, |s| eat_spaces(c, s));
                        ok(s, |s| lookahead_fn(|c, s| skip_ch_fn('#', c, s), c, s))
                    },
                    c,
                    s,
                )
            });
            let s = ok(s, |s| {
                if position_ok(&ctxt, &to_position(input(c).file_map(), s.pos())) {
                    s
                } else {
                    let msg = format!("'#' (header) to start at column {}", ctxt.base_column());
                    let at = s.pos().clone();
                    mk_error_at(s, &msg, at, None)
                }
            });
            ok(s, |s| {
                let col = current_column(c, &s);
                let s = with_info_syntax_fn(
                    |c, s| many1_fn(|c, s| skip_ch_fn('#', c, s), c, s),
                    |info, _, s| fake_atom("header(", info, s),
                    c,
                    s,
                );
                ok(s, |s| {
                    let col2 = current_column(c, &s);
                    let s = skip_ch_fn(' ', c, s);
                    let s = ok(s, |s| eat_spaces(c, s));
                    let s = ok(s, |s| {
                        lookahead_fn(
                            |c, s| satisfy(|x| x != '\n' as u32, "non-newline", c, s),
                            c,
                            s,
                        )
                    });
                    let s = ok(s, |s| {
                        let level = col2.sub(&col).sub(&Nat::small(1));
                        let lit = Syntax::node(
                            SourceInfo::none(),
                            num_lit_kind(),
                            LArray::from_vec(vec![Syntax::atom(
                                SourceInfo::none(),
                                ls(&level.to_string()),
                            )]),
                        );
                        push_syntax(s, lit)
                    });
                    let s = ok(s, |s| fake_atom(")", SourceInfo::none(), s));
                    let s = ok(s, |s| fake_atom("{", SourceInfo::none(), s));
                    let s = ok(s, |s| text_line(false, c, s));
                    ok(s, |s| fake_atom_here("}", c, s))
                })
            })
        },
        c,
        s,
    )
}

/// `codeBlock.deIndent n str`: `n` characters dropped from each line, each line ended by a newline.
fn de_indent(n: usize, str: String) -> String {
    let str = if !str.is_empty() && str.ends_with('\n') {
        str[..str.len() - 1].to_string()
    } else {
        str
    };
    let mut out = String::new();
    for line in str.split('\n') {
        out.extend(line.chars().skip(n));
        out.push('\n');
    }
    out
}

/// `codeBlock.codeFrom col width`: a line of code, indented at least `col` and not a closing fence.
fn code_from(
    ctxt: &BlockCtxt,
    col: &Nat,
    width: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let (ctxt, col) = (ctxt.clone(), col.clone());
    let s = atomic_fn(
        move |c, s| {
            let s = bol(&ctxt, c, s);
            let s = ok(s, |s| eat_spaces(c, s));
            let s = ok(s, |s| guard_min_column(&col, c, s));
            ok(s, |s| {
                not_followed_by_fn(
                    move |c, s| at_least_fn(width, |c, s| skip_ch_fn('`', c, s), c, s),
                    "ending fence",
                    c,
                    s,
                )
            })
        },
        c,
        s,
    );
    let s = ok(s, |s| {
        many_fn(
            |c, s| satisfy(|x| x != '\n' as u32, "non-newline", c, s),
            c,
            s,
        )
    });
    ok(s, |s| satisfy(|x| x == '\n' as u32, "newline", c, s))
}

/// `codeBlock.closeFence col width`.
fn code_close_fence(
    ctxt: &BlockCtxt,
    col: &Nat,
    width: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = bol(ctxt, c, s);
    let s = ok(s, |s| eat_spaces(c, s));
    let s = ok(s, |s| {
        guard_column(|x| x == col, &format!("column {col}"), c, s)
    });
    let s = ok(s, |s| {
        atomic_fn(
            move |c, s| {
                as_string_fn(
                    move |c, s| rep_fn(width, |c, s| skip_ch_fn('`', c, s), c, s),
                    c,
                    s,
                )
            },
            c,
            s,
        )
    });
    let s = ok(s, |s| {
        not_followed_by_fn(|c, s| skip_ch_fn('`', c, s), "extra `", c, s)
    });
    let s = ok(s, |s| eat_spaces(c, s));
    ok(s, |s| {
        alternatives(
            vec![
                rs(|c, s| satisfy(|x| x == '\n' as u32, "newline", c, s)),
                rs(b::eoi_fn),
            ],
            c,
            s,
        )
    })
}

/// `codeBlock ctxt`: a fenced code block, its string literal already stripped of the fences'
/// indentation.
pub fn code_block(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("codeblock"),
        move |c, s| {
            let min = ctxt.min_indent().clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = eat_spaces(c, s);
                    let s = ok(s, |s| guard_min_column(&min, c, s));
                    let s = ok(s, |s| push_column(c, s));
                    ok(s, |s| {
                        as_string_fn(
                            |c, s| at_least_fn(3, |c, s| skip_ch_fn('`', c, s), c, s),
                            c,
                            s,
                        )
                    })
                },
                c,
                s,
            );
            ok(s, |s| {
                // `withIndentColumn`: the column literal under the opener.
                let size = state_stack_size(&s);
                // (`size - 2` in `Nat`: a stack that hides more than it has can have one element here, and it's that one)
                let col_stx = stack_get(s.stx_stack(), size.saturating_sub(2));
                let col = match col_stx.view() {
                    SyntaxView::Node { kind, args, .. }
                        if *kind == qn("column") && args.len() == 1 =>
                    {
                        match args.iter().next().expect("one argument").view() {
                            SyntaxView::Atom { val, .. } => {
                                digits_to_nat(val.as_str()).ok_or_else(|| {
                                    format!("Internal error - not a Nat {}", val.as_str())
                                })
                            }
                            _ => Err(format!(
                                "Internal error - not a column node {}",
                                stx_string(&col_stx)
                            )),
                        }
                    }
                    _ => Err(format!(
                        "Internal error - not a column node {}",
                        stx_string(&col_stx)
                    )),
                };
                let col = match col {
                    Ok(col) => col,
                    Err(msg) => return mk_error(s, &msg),
                };
                let opener = stack_get(s.stx_stack(), size.saturating_sub(1));
                let s = push_syntax(pop_syntax(pop_syntax(s)), opener);
                let ctxt = ctxt.clone();
                recover_unindent(
                    col.clone(),
                    move |c, s| {
                        // (the backticks that were read: no more than the text has)
                        let text = input(c).input_string().as_bytes();
                        let width = current_column(c, &s).sub(&col).cut().min(text.len());
                        let s = eat_spaces(c, s);
                        let s = ok(s, |s| optional_fn(|c, s| name_and_args(None, c, s), c, s));
                        let s = ok(s, |s| {
                            as_string_fn(
                                |c, s| {
                                    recover_eol_at_err_pos(
                                        |c, s| {
                                            newline_or_unexpected(
                                                "positional argument, named argument, flag, or newline",
                                                c,
                                                s,
                                            )
                                        },
                                        c,
                                        s,
                                    )
                                },
                                c,
                                s,
                            )
                        });
                        let (ctxt1, col1) = (ctxt.clone(), col.clone());
                        let s = ok(s, |s| {
                            node_fn(
                                str_lit_kind(),
                                move |c, s| {
                                    // (no line has more letters than that)
                                    let text = input(c).input_string().as_bytes();
                                    let dropped = col1.cut().min(text.len());
                                    as_string_fn_with(
                                        move |c, s| {
                                            many_fn(
                                                move |c, s| {
                                                    let (ctxt1, col1) =
                                                        (ctxt1.clone(), col1.clone());
                                                    alternatives(
                                                        vec![
                                                            rs(|c, s| atomic_fn(blank_line, c, s)),
                                                            rs(move |c, s| {
                                                                code_from(
                                                                    &ctxt1, &col1, width, c, s,
                                                                )
                                                            }),
                                                        ],
                                                        c,
                                                        s,
                                                    )
                                                },
                                                c,
                                                s,
                                            )
                                        },
                                        true,
                                        &|x| de_indent(dropped, x),
                                        c,
                                        s,
                                    )
                                },
                                c,
                                s,
                            )
                        });
                        ok(s, |s| code_close_fence(&ctxt, &col, width, c, s))
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `directive.withFence atDepth p`: `p` of the fence atom `atDepth` below the stack's top.
fn with_fence(
    at_depth: usize,
    p: impl FnOnce(&SourceInfo, &str, &ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let size = state_stack_size(&s);
    // (in `Nat`: the lowest element where there are fewer)
    let stx = stack_get(s.stx_stack(), size.saturating_sub(at_depth + 1));
    match stx.view() {
        SyntaxView::Atom { info, val } => {
            if val.as_str().chars().all(|x| x == ':') {
                p(info, val.as_str(), c, s)
            } else {
                let msg = format!(
                    "Internal error - index {at_depth} wasn't the directive fence - it was the atom {}",
                    val.as_str()
                );
                mk_error(s, &msg)
            }
        }
        SyntaxView::Missing => push_syntax(s, Syntax::missing()),
        _ => {
            let st = s.stx_stack().clone();
            // `s.stxStack.pop.pop.back`, for `k` times `pop`
            let back = |k: usize| {
                let st = (0..k).fold(st.clone(), |st, _| stack_pop(st));
                stx_string(&stack_back(&st))
            };
            let msg = format!(
                "Internal error - index {at_depth} wasn't the directive fence - it was {} in {}, {}, {}, {}",
                stx_string(&stx),
                back(0),
                back(1),
                back(2),
                back(3)
            );
            mk_error(s, &msg)
        }
    }
}

/// `toString stx` (`instToStringSyntax`).
fn stx_string(stx: &Syntax) -> String {
    let f = Closure::cast_ref(
        slean_init::lean_globals::init::data::format::syntax::INST_TO_STRING
            .get()
            .as_obj(),
    )
    .clone();
    LString::from_obj(f.apply1(stx.clone().into_obj()))
        .as_str()
        .to_string()
}

/// `SourceInfo.getPos?`.
fn info_pos(info: &SourceInfo) -> Option<&PosRaw> {
    match info.view() {
        SourceInfoView::Original { pos: p, .. } | SourceInfoView::Synthetic { pos: p, .. } => {
            Some(p)
        }
        _ => None,
    }
}

/// `directive.closeFence line width`.
fn directive_close_fence(
    ctxt: &BlockCtxt,
    line: &Nat,
    width: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let fence = ":".repeat(width);
    let description = format!("closing '{fence}' for directive from line {line}");
    bol_then(
        ctxt,
        |c, s| {
            let s = eat_spaces(c, s);
            let s = ok(s, |s| str_fn_as_string(&fence, c, s));
            let s = ok(s, |s| {
                not_followed_by_fn(|c, s| ch_fn(':', c, s), "':'", c, s)
            });
            let s = ok(s, |s| eat_spaces(c, s));
            ok(s, |s| {
                ignore(
                    |c, s| {
                        alternatives(
                            vec![
                                rs(|c, s| {
                                    atomic_fn(
                                        |c, s| satisfy(|x| x == '\n' as u32, "newline", c, s),
                                        c,
                                        s,
                                    )
                                }),
                                rs(b::eoi_fn),
                            ],
                            c,
                            s,
                        )
                    },
                    c,
                    s,
                )
            })
        },
        &description,
        c,
        s,
    )
}

/// `directive ctxt`: `:::name args`, blocks, and a closing fence of the same width and column.
pub fn directive(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("directive"),
        move |c, s| {
            let ctxt1 = ctxt.clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = eat_spaces(c, s);
                    let s = ok(s, |s| guard_min_column(ctxt1.min_indent(), c, s));
                    let s = ok(s, |s| {
                        as_string_fn(
                            |c, s| at_least_fn(3, |c, s| skip_ch_fn(':', c, s), c, s),
                            c,
                            s,
                        )
                    });
                    // `guardOpenerSize`
                    let s = ok(s, |s| {
                        let max = ctxt1.max_directive().get().cloned();
                        with_fence(
                            0,
                            move |_, str, _, s| match max {
                                Some(m) if Nat::small(str.len()) >= m => {
                                    mk_error(s, "Too many ':'s here")
                                }
                                _ => s,
                            },
                            c,
                            s,
                        )
                    });
                    let s = ok(s, |s| eat_spaces(c, s));
                    ok(s, |s| {
                        recover_eol_with_at_err_pos(
                            vec![
                                Syntax::missing(),
                                Syntax::node(SourceInfo::none(), b::null_kind(), LArray::new()),
                            ],
                            |c, s| {
                                let s = name_and_args(None, c, s);
                                ok(s, |s| {
                                    newline_or_unexpected(
                                        "positional argument, named argument, flag, or newline",
                                        c,
                                        s,
                                    )
                                })
                            },
                            c,
                            s,
                        )
                    })
                },
                c,
                s,
            );
            let s = ok(s, |s| fake_atom("\n", SourceInfo::none(), s));
            let s = ok(s, |s| ignore(|c, s| many_fn(blank_line, c, s), c, s));
            ok(s, |s| {
                with_fence(
                    3,
                    |info, fence, c, s| {
                        let fm = input(c).file_map();
                        let open = to_position(fm, info_pos(info).expect("a fence position"));
                        let (line, col) = (open.line().clone(), open.column().clone());
                        let width = fence.len();
                        let inner = with_min_indent(&ctxt, col.clone())
                            .with_max_directive(LOption::some(Nat::small(width)));
                        let s = blocks(&inner, c, s);
                        let ctxt = ctxt.clone();
                        ok(s, |s| {
                            recover_here_with(
                                vec![Syntax::missing()],
                                move |c, s| {
                                    let s = directive_close_fence(&ctxt, &line, width, c, s);
                                    ok(s, |s| {
                                        with_fence(
                                            0,
                                            |info, _, c, s| {
                                                let at = info_pos(info).expect("a fence position");
                                                let close = to_position(input(c).file_map(), at);
                                                let close_col = close.column();
                                                if *close_col != col {
                                                    let msg = format!(
                                                        "closing '{}' from directive on line {line} at column {col}, but it's at column {close_col}",
                                                        ":".repeat(width)
                                                    );
                                                    mk_error_at(s, &msg, at.clone(), None)
                                                } else {
                                                    s
                                                }
                                            },
                                            c,
                                            s,
                                        )
                                    })
                                },
                                c,
                                s,
                            )
                        })
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `block_command ctxt`: `{name args}` on a line of its own.
pub fn block_command(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = s.pos().clone();
    let ini_sz = state_stack_size(&s);
    let restore_pos_on_err = |s: ParserState| {
        if has_error(&s) {
            s.with_pos(ini_pos.clone())
        } else {
            s
        }
    };
    let s = eat_spaces(c, s);
    if has_error(&s) {
        return restore_pos_on_err(s);
    }
    let s = guard_min_column(ctxt.min_indent(), c, s);
    let s = ok(s, |s| atomic_fn(|c, s| ch_fn('{', c, s), c, s));
    let s = ok(s, |s| name_and_args(None, c, s));
    let s = ok(s, |s| name_arg_whitespace(None, c, s));
    let s = ok(s, |s| ch_fn('}', c, s));
    let s = ok(s, |s| eat_spaces(c, s));
    let s = ok(s, |s| {
        ignore(
            |c, s| {
                alternatives(
                    vec![
                        rs(|c, s| satisfy(|x| x == '\n' as u32, "newline", c, s)),
                        rs(b::eoi_fn),
                    ],
                    c,
                    s,
                )
            },
            c,
            s,
        )
    });
    if has_error(&s) {
        restore_pos_on_err(s)
    } else {
        mk_node(s, syn("command"), ini_sz)
    }
}

/// `ignoreFn (bol c >> eatSpaces >> guardMinColumn c.minIndent)`.
fn ref_line_start(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    ignore(
        |c, s| {
            let s = bol(ctxt, c, s);
            let s = ok(s, |s| eat_spaces(c, s));
            ok(s, |s| guard_min_column(ctxt.min_indent(), c, s))
        },
        c,
        s,
    )
}

/// `linkRef c`: `[name]: url` on a line.
pub fn link_ref(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("link_ref"),
        move |c, s| {
            let ctxt = ctxt.clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = ref_line_start(&ctxt, c, s);
                    let s = ok(s, |s| ch_fn('[', c, s));
                    let s = ok(s, |s| {
                        node_fn(
                            str_lit_kind(),
                            |c, s| {
                                as_quoted_fn(
                                    |c, s| {
                                        let s = satisfy_esc_fn(
                                            |x| x != ']' as u32 && x != '^' as u32,
                                            "not ']' or '^'",
                                            c,
                                            s,
                                        );
                                        ok(s, |s| {
                                            many_fn(
                                                |c, s| {
                                                    satisfy_esc_fn(
                                                        |x| x != ']' as u32,
                                                        "not ']'",
                                                        c,
                                                        s,
                                                    )
                                                },
                                                c,
                                                s,
                                            )
                                        })
                                    },
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        )
                    });
                    ok(s, |s| str_fn("]:", c, s))
                },
                c,
                s,
            );
            let s = ok(s, |s| eat_spaces(c, s));
            let s = ok(s, |s| {
                node_fn(
                    str_lit_kind(),
                    |c, s| as_quoted_fn(|c, s| take_while(|x| x != '\n' as u32, c, s), c, s),
                    c,
                    s,
                )
            });
            ok(s, |s| {
                ignore(
                    |c, s| {
                        alternatives(
                            vec![
                                rs(|c, s| satisfy(|x| x == '\n' as u32, "newline", c, s)),
                                rs(b::eoi_fn),
                            ],
                            c,
                            s,
                        )
                    },
                    c,
                    s,
                )
            })
        },
        c,
        s,
    )
}

/// `footnoteRef c`: `[^name]: text`.
pub fn footnote_ref(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    node_fn(
        syn("footnote_ref"),
        move |c, s| {
            let ctxt1 = ctxt.clone();
            let s = atomic_fn(
                move |c, s| {
                    let s = ref_line_start(&ctxt1, c, s);
                    let s = ok(s, |s| str_fn("[^", c, s));
                    let s = ok(s, |s| {
                        node_fn(
                            str_lit_kind(),
                            |c, s| {
                                as_quoted_fn(
                                    |c, s| {
                                        many1_fn(
                                            |c, s| {
                                                satisfy_esc_fn(|x| x != ']' as u32, "not ']'", c, s)
                                            },
                                            c,
                                            s,
                                        )
                                    },
                                    c,
                                    s,
                                )
                            },
                            c,
                            s,
                        )
                    });
                    ok(s, |s| str_fn("]:", c, s))
                },
                c,
                s,
            );
            let s = ok(s, |s| eat_spaces(c, s));
            let s = ok(s, |s| {
                not_followed_by_fn(block_opener, "block opener", c, s)
            });
            let s = ok(s, |s| guard_min_column(ctxt.min_indent(), c, s));
            ok(s, |s| text_line(true, c, s))
        },
        c,
        s,
    )
}

/// `block c`: any block.
pub fn block_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let k = |f: fn(&BlockCtxt, &ParserContext, ParserState) -> ParserState| {
        let ctxt = ctxt.clone();
        rs(move |c, s| f(&ctxt, c, s))
    };
    let specials = vec![
        k(block_command),
        k(unordered_list),
        k(ordered_list),
        k(definition_list),
        k(header),
        k(code_block),
        k(directive),
        k(blockquote),
        k(link_ref),
        k(footnote_ref),
        k(metadata_block),
    ];
    let para_ = k(para);
    alternatives(
        vec![
            rs(move |c, s| {
                expected_fn(
                    "block opener (at line start: '#', '>', ':', '*', '-', '+', '1.', '```', '%%%', '{..}')",
                    |c, s| alternatives(specials.clone(), c, s),
                    c,
                    s,
                )
            }),
            para_,
        ],
        c,
        s,
    )
}

/// `blocks c`: zero or more blocks.
pub fn blocks(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    b::sep_by_fn(
        true,
        &rs(move |c, s| block_fn(&ctxt, c, s)),
        &rs(block_sep),
        c,
        s,
    )
}

/// `blocks1 c`: one or more blocks.
pub fn blocks1(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ctxt = ctxt.clone();
    b::sep_by1_fn(
        true,
        &rs(move |c, s| block_fn(&ctxt, c, s)),
        &rs(block_sep),
        c,
        s,
    )
}

/// `document blockContext`: blank lines, then zero or more blocks.
pub fn document_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let s = ignore(eat_spaces, c, s);
    let s = ok(s, |s| ignore(|c, s| many_fn(blank_line, c, s), c, s));
    ok(s, |s| blocks(ctxt, c, s))
}

// ---------------------------------------------------------------------------------------------
// `ifVerso`, `ifVersoModuleDocs`, `withoutVersoSyntax`

use lean_types::lean::parser::types::{Parser, ParserApi, ParserInfo};

/// `doc.verso.get c.options`.
fn verso(c: &ParserContext) -> bool {
    let core = c.to_parser_context_core();
    let opts = core.to_parser_module_context().options();
    crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::doc_string::extension::DOC_VERSO.get(),
    )
}

/// `ifVersoFn ifVerso ifNotVerso`: by the `doc.verso` option.
pub fn if_verso_fn(
    if_verso: &Closure,
    if_not: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if verso(c) {
        run(if_verso, c, s)
    } else {
        run(if_not, c, s)
    }
}

/// `ifVersoModuleDocsFn ifVerso ifNotVerso`: by `doc.verso.module`, else `doc.verso`.
pub fn if_verso_module_docs_fn(
    if_verso: &Closure,
    if_not: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let core = c.to_parser_context_core();
    let opts = core.to_parser_module_context().options();
    let of_modules = crate::lean_globals::lean::doc_string::extension::DOC_VERSO_MODULE.get();
    // (`contains`, then `getBool`: set to what is no Boolean it's off, and not left to `doc.verso`)
    let use_verso = if crate::data::data::options::contains(opts, of_modules.name()) {
        crate::data::data::options::get_q(opts, of_modules).unwrap_or(false)
    } else {
        verso(c)
    };
    if use_verso {
        run(if_verso, c, s)
    } else {
        run(if_not, c, s)
    }
}

/// `ifVerso ifVerso ifNotVerso`.
pub fn if_verso(a: &Parser, b2: &Parser) -> Parser {
    // the default (empty) info
    let info: ParserInfo = b::info_default();
    b::mk_parser(
        info,
        super::imports::if_verso_fn_pap(a.r#fn().clone(), b2.r#fn().clone()),
    )
}

/// `ifVersoModuleDocs ifVerso ifNotVerso`.
pub fn if_verso_module_docs(a: &Parser, b2: &Parser) -> Parser {
    // the default (empty) info
    let info: ParserInfo = b::info_default();
    b::mk_parser(
        info,
        super::imports::if_verso_module_docs_fn_pap(a.r#fn().clone(), b2.r#fn().clone()),
    )
}

/// `withoutVersoSyntax p`: `p` with `doc.verso` off.
pub fn without_verso_syntax(p: &Parser) -> Parser {
    let f = super::imports::without_verso_lam_pap();
    b::mk_parser(
        p.info().clone(),
        super::imports::adapt_uncacheable_context_fn_pap(f.into_obj(), p.r#fn().clone()),
    )
}

use lean_obj::Obj;
/// Whether `e` is the pretty printer's backtrack exception (`backtrackExceptionId`).
fn is_pp_backtrack(e: &lean_types::lean::exception::Exception) -> bool {
    use lean_types::lean::exception::ExceptionView;
    match e.view() {
        ExceptionView::Internal { id, .. } => {
            id.idx()
                == crate::lean_globals::lean::pretty_printer::basic::BACKTRACK_EXCEPTION_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}

/// `f1 <|> f2` at `FormatterM` (`FormatterM.orElse`): `f2` from `f1`'s initial state when `f1`
/// backtracks.
fn formatter_or_else(
    m: &mut lean_types::monad::FormatterM<'_>,
    f1: Obj,
    f2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::exception::Exception;
    let s = m.get_state();
    match lean_obj::closure::Closure::from_obj(f1)
        .into_call(m, Vec::new())
        .map_err(Exception::from_obj)
    {
        Err(e) if is_pp_backtrack(&e) => {
            m.state().set(s);
            lean_obj::closure::Closure::from_obj(f2)
                .into_call(m, Vec::new())
                .map_err(Exception::from_obj)
        }
        r => r,
    }
}

/// `p1 <|> p2` at `ParenthesizerM` (`ParenthesizerM.orElse`).
fn parenthesizer_or_else(
    m: &mut lean_types::monad::ParenthesizerM<'_>,
    p1: Obj,
    p2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::exception::Exception;
    let s = m.get_state();
    match lean_obj::closure::Closure::from_obj(p1)
        .into_call(m, Vec::new())
        .map_err(Exception::from_obj)
    {
        Err(e) if is_pp_backtrack(&e) => {
            m.state().set(s);
            lean_obj::closure::Closure::from_obj(p2)
                .into_call(m, Vec::new())
                .map_err(Exception::from_obj)
        }
        r => r,
    }
}

/// `Lean.Doc.Parser.ifVerso.formatter f1 f2` (src/Lean/DocString/Parser.lean): `f1 <|> f2`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVerso.formatter", boxed, types(ret = "()"))]
pub fn if_verso_formatter(
    m: &mut lean_types::monad::FormatterM<'_>,
    f1: Obj,
    f2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    formatter_or_else(m, f1, f2)
}

/// `Lean.Doc.Parser.ifVerso.parenthesizer p1 p2`: `p1 <|> p2`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVerso.parenthesizer", boxed, types(ret = "()"))]
pub fn if_verso_parenthesizer(
    m: &mut lean_types::monad::ParenthesizerM<'_>,
    p1: Obj,
    p2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    parenthesizer_or_else(m, p1, p2)
}

/// `Lean.Doc.Parser.ifVersoModuleDocs.formatter f1 f2`: `f1 <|> f2`.
#[lean_obj::lean_export(
    "Lean.Doc.Parser.ifVersoModuleDocs.formatter",
    boxed,
    types(ret = "()")
)]
pub fn if_verso_module_docs_formatter(
    m: &mut lean_types::monad::FormatterM<'_>,
    f1: Obj,
    f2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    formatter_or_else(m, f1, f2)
}

/// `Lean.Doc.Parser.ifVersoModuleDocs.parenthesizer p1 p2`: `p1 <|> p2`.
#[lean_obj::lean_export(
    "Lean.Doc.Parser.ifVersoModuleDocs.parenthesizer",
    boxed,
    types(ret = "()")
)]
pub fn if_verso_module_docs_parenthesizer(
    m: &mut lean_types::monad::ParenthesizerM<'_>,
    p1: Obj,
    p2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    parenthesizer_or_else(m, p1, p2)
}

/// `withoutVersoSyntax._lam_0` (src/Lean/DocString/Parser.lean): `fun c => { c with options :=
/// c.options.set `doc.verso false }`, the context adaptation its closure carries.
#[lean_obj::lean_export("Lean.Doc.Parser.withoutVersoSyntax._lam_0")]
pub fn without_verso_syntax_lam_0(c: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::kv_map::DataValueApi as _;
    let c = ParserContext::from_obj(c);
    let core = c.to_parser_context_core().clone();
    let m = core.to_parser_module_context().clone();
    let name = Name::str(Name::str(Name::anonymous(), ls("doc")), ls("verso"));
    let opts = crate::data::data::options::insert(
        m.options().clone(),
        name,
        lean_types::lean::data::kv_map::DataValue::of_bool(false),
    );
    ParserContext::mk(core.with_to_parser_module_context(m.with_options(opts))).into_obj()
}
