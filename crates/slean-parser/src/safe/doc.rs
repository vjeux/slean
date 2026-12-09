//! Port of Lean v4.36.0's `src/Lean/DocString/Parser.lean` (Verso docstring parser; Copyright
//! Lean FRO, LLC, Apache 2.0) on lean-obj's safe API: the parser functions over `ParserContext`
//! and `ParserState`, as the rest of slean-parser's safe port. Part 1: the combinators and
//! whitespace helpers (`atomicFn'` … `atomAt`).

#![forbid(unsafe_code)]

use super::basic::{self as b, CharPred};
use super::types::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::containers::{List, Prod};
use lean_types::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoApi, SourceInfoView, SubstringRaw, SubstringRawApi, Syntax,
    SyntaxApi, SyntaxView,
};
use lean_types::lean::parser::types::{
    InputContextApi, ParserContext, ParserState, ParserStateApi,
};
use lean_types::prelude::*;

fn ls(s: &str) -> LString {
    LString::new(s)
}

fn null_kind() -> Name {
    Name::str(Name::anonymous(), ls("null"))
}

fn input(c: &ParserContext) -> &lean_types::lean::parser::types::InputContext {
    input_of(c)
}

fn at_end(c: &ParserContext, i: usize) -> bool {
    input_at_end(input(c), i)
}

fn get(c: &ParserContext, i: usize) -> u32 {
    input_get(input(c), i)
}

fn input_str(c: &ParserContext) -> LString {
    input(c).input_string().clone()
}

/// `atomicFn' p`: like `atomicFn`, and also rewinds `p`'s recovered errors and syntax stack.
pub fn atomic_fn_prime(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = state_pos(&s);
    let ini_sz = s.stx_stack().clone();
    let ini_sz = stack_size(&ini_sz);
    let ini_errs = s.recovered_errors().clone();
    let r = run(p, c, s);
    if has_error(&r) {
        let stack = stack_shrink(r.stx_stack().clone(), ini_sz);
        ParserState::mk(
            stack,
            r.lhs_prec().clone(),
            pos(ini_pos),
            r.cache().clone(),
            r.error_msg().clone(),
            ini_errs,
        )
    } else {
        r
    }
}

/// `atLeastAux n p`.
pub fn at_least_aux(n: &Nat, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let mut n = n.to_small().unwrap_or(usize::MAX);
    let mut s = s;
    loop {
        let ini_sz = state_stack_size(&s);
        let ini_pos = state_pos(&s);
        s = run(p, c, s);
        if has_error(&s) {
            return if ini_pos == state_pos(&s) && n == 0 {
                restore(s, ini_sz, ini_pos)
            } else {
                s
            };
        }
        if ini_pos == state_pos(&s) {
            return mk_unexpected_error(
                s,
                ls(
                    "invalid 'atLeast' parser combinator application, parser did not consume anything",
                ),
                List::nil(),
                false,
            );
        }
        if state_stack_size(&s) > ini_sz + 1 {
            s = mk_node(s, null_kind(), ini_sz);
        }
        n = n.saturating_sub(1);
    }
}

/// `atLeastFn n p`.
pub fn at_least_fn(n: &Nat, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = at_least_aux(n, p, c, s);
    mk_node(s, null_kind(), ini_sz)
}

/// `skipFn`: does nothing.
pub fn skip_fn(_c: &ParserContext, s: ParserState) -> ParserState {
    s
}

/// `eatSpaces`: `takeWhileFn (· == ' ')`.
pub fn eat_spaces(c: &ParserContext, s: ParserState) -> ParserState {
    b::take_while_fn(CharPred::Rust(|ch| ch == ' ' as u32), c, s)
}

/// `repFn n p`: `p` `n` times.
pub fn rep_fn(n: &Nat, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let mut s = s;
    for _ in 0..n.to_small().unwrap_or(usize::MAX) {
        s = run(p, c, s);
        if has_error(&s) {
            return s;
        }
    }
    s
}

/// `describeChar ch`: newline and tab by name, other characters quoted.
pub fn describe_char(ch: u32) -> LString {
    match char::from_u32(ch) {
        Some('\n') => ls("newline"),
        Some('\t') => ls("tab"),
        Some(c) => LString::new(&format!("'{c}'")),
        None => ls("''"),
    }
}

/// `expectFn p expected`.
pub fn expect_fn(
    p: &Closure,
    expected: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        return mk_eoi_error(s, List::from_vec(vec![expected.clone()]));
    }
    let ch = get(c, i);
    if p.apply1(lean_obj::Obj::boxed(ch as usize)).unbox() == Some(1) {
        next(s, input(c), i)
    } else {
        let msg = format!("unexpected {}", describe_char(ch).as_str());
        mk_unexpected_error(
            s,
            LString::new(&msg),
            List::from_vec(vec![expected.clone()]),
            false,
        )
    }
}

/// `expectedFn msg p`: an error at the start position becomes `expected msg`.
pub fn expected_fn(msg: &LString, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = state_pos(&s);
    let s = run(p, c, s);
    if has_error(&s) && state_pos(&s) == ini_pos {
        set_error(s, error_expected(List::from_vec(vec![msg.clone()])))
    } else {
        s
    }
}

/// `atMostAux n p msg`.
pub fn at_most_aux(
    n: &Nat,
    p: &Closure,
    msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let mut n = n.to_small().unwrap_or(usize::MAX);
    let mut s = s;
    loop {
        let ini_sz = state_stack_size(&s);
        let ini_pos = state_pos(&s);
        if n == 0 {
            return b::not_followed_by_fn(p, msg, c, s);
        }
        s = run(p, c, s);
        if has_error(&s) {
            return if ini_pos == state_pos(&s) {
                restore(s, ini_sz, ini_pos)
            } else {
                s
            };
        }
        if ini_pos == state_pos(&s) {
            return mk_unexpected_error(
                s,
                ls(
                    "invalid 'atMost' parser combinator application, parser did not consume anything",
                ),
                List::nil(),
                false,
            );
        }
        if state_stack_size(&s) > ini_sz + 1 {
            s = mk_node(s, null_kind(), ini_sz);
        }
        n -= 1;
    }
}

/// `atMostFn n p msg`.
pub fn at_most_fn(
    n: &Nat,
    p: &Closure,
    msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = at_most_aux(n, p, msg, c, s);
    mk_node(s, null_kind(), ini_sz)
}

/// `isRefNameChar`: characters allowed in footnote and link reference names.
pub fn is_ref_name_char(ch: u32) -> bool {
    !matches!(
        char::from_u32(ch),
        Some('[' | ']' | '^' | '\\' | '\n' | '\t')
    )
}

/// `satisfyEscFn p errorMsg`: like `satisfyFn`, letting any escape sequence through.
pub fn satisfy_esc_fn(
    p: &Closure,
    error_msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        return mk_eoi_error(s, List::nil());
    }
    let ch = get(c, i);
    if ch == '\\' as u32 {
        let s = next(s, input(c), i);
        let i = state_pos(&s);
        if at_end(c, i) {
            mk_eoi_error(s, List::nil())
        } else {
            next(s, input(c), i)
        }
    } else if p.apply1(lean_obj::Obj::boxed(ch as usize)).unbox() == Some(1) {
        next(s, input(c), i)
    } else {
        mk_unexpected_error(s, error_msg.clone(), List::nil(), false)
    }
}

/// `takeUntilEscFn p`.
pub fn take_until_esc_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let mut s = s;
    loop {
        let i = state_pos(&s);
        if at_end(c, i) {
            return s;
        }
        let ch = get(c, i);
        if ch == '\\' as u32 {
            s = next(s, input(c), i);
            let i = state_pos(&s);
            if at_end(c, i) {
                return mk_eoi_error(s, List::nil());
            }
            s = next(s, input(c), i);
        } else if p.apply1(lean_obj::Obj::boxed(ch as usize)).unbox() == Some(1) {
            return s;
        } else {
            s = next(s, input(c), i);
        }
    }
}

/// `ignoreFn p`: parses as `p` and discards the result.
pub fn ignore_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = run(p, c, s);
    shrink_stack(s, ini_sz)
}

fn original(lead: SubstringRaw, p: PosRaw, trail: SubstringRaw, stop: PosRaw) -> SourceInfo {
    SourceInfo::original(lead, p, trail, stop)
}

/// `extendLastTrailing input stopPos stx`: extends the trailing whitespace of the last token in
/// `stx` to `stopPos`; the flag says whether there was one.
pub fn extend_last_trailing(input: &LString, stop_pos: &PosRaw, stx: Syntax) -> (Syntax, bool) {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let (info, kind) = (info.clone(), kind.clone());
            let mut v: Vec<Syntax> = args.iter().cloned().collect();
            let mut i = v.len();
            let mut done = false;
            while i > 0 {
                i -= 1;
                let (a, ext) = extend_last_trailing(input, stop_pos, v[i].clone());
                v[i] = a;
                if ext {
                    done = true;
                    break;
                }
            }
            (Syntax::node(info, kind, LArray::from_vec(v)), done)
        }
        SyntaxView::Atom { info, val } => match info.view() {
            SourceInfoView::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => {
                let trail = SubstringRaw::mk(
                    input.clone(),
                    trailing.start_pos().clone(),
                    stop_pos.clone(),
                );
                let info = original(leading.clone(), pos.clone(), trail, end_pos.clone());
                (Syntax::atom(info, val.clone()), true)
            }
            _ => (stx.clone(), false),
        },
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => match info.view() {
            SourceInfoView::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => {
                let trail = SubstringRaw::mk(
                    input.clone(),
                    trailing.start_pos().clone(),
                    stop_pos.clone(),
                );
                let info = original(leading.clone(), pos.clone(), trail, end_pos.clone());
                (
                    Syntax::ident(info, raw_val.clone(), val.clone(), preresolved.clone()),
                    true,
                )
            }
            _ => (stx.clone(), false),
        },
        _ => (stx, false),
    }
}

/// `extendTrailingAbove input base stopPos s`: extends the most recent token among the stack
/// elements above `base`.
pub fn extend_trailing_above(
    input: &LString,
    base: usize,
    stop_pos: &PosRaw,
    s: ParserState,
) -> (ParserState, bool) {
    let mut s = s;
    let mut saved: Vec<Syntax> = Vec::new();
    let mut extended = false;
    while state_stack_size(&s) > base {
        let top = stack_back(s.stx_stack());
        s = pop_syntax(s);
        let (top, ext) = extend_last_trailing(input, stop_pos, top);
        if ext {
            s = push_syntax(s, top);
            extended = true;
            break;
        } else {
            saved.push(top);
        }
    }
    for t in saved.into_iter().rev() {
        s = push_syntax(s, t);
    }
    (s, extended)
}

/// `wsFallback ws base`.
pub fn ws_fallback(ws: &Closure, base: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let start = state_pos(&s);
    let s = run(ws, c, s);
    if has_error(&s) || state_pos(&s) == start {
        s
    } else {
        let p = pos(state_pos(&s));
        extend_trailing_above(&input_str(c), base, &p, s).0
    }
}

/// `withTrailing ws`.
pub fn with_trailing(ws: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let base = state_stack_size(&s).saturating_sub(1);
    ws_fallback(ws, base, c, s)
}

/// `lineTailWsFn`: spaces and newlines.
pub fn line_tail_ws_fn(c: &ParserContext, s: ParserState) -> ParserState {
    b::take_while_fn(
        CharPred::Rust(|ch| ch == ' ' as u32 || ch == '\n' as u32),
        c,
        s,
    )
}

/// `eatIndent col`: up to `col` spaces.
pub fn eat_indent(col: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    let mut s = s;
    for _ in 0..col.to_small().unwrap_or(usize::MAX) {
        let i = state_pos(&s);
        if at_end(c, i) || get(c, i) != ' ' as u32 {
            return s;
        }
        s = next(s, input(c), i);
    }
    s
}

/// `afterLineEnd c s`: whether the character before the position is a newline.
pub fn after_line_end(c: &ParserContext, s: &ParserState) -> bool {
    let p = state_pos(s);
    p > 0 && get(c, input_prev(input(c), p)) == '\n' as u32
}

/// `codeLineTailWs col`.
pub fn code_line_tail_ws(col: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    if after_line_end(c, &s) {
        eat_indent(col, c, s)
    } else {
        s
    }
}

/// `consumedLineEnd s`: whether the most recent token's trailing whitespace ends here and holds a
/// newline.
pub fn consumed_line_end(s: &ParserState) -> bool {
    let st = s.stx_stack();
    let mut i = stack_size(st);
    while i > 0 {
        i -= 1;
        let info = lean_calls::init::meta::defs::get_tail_info(&stack_get(st, i));
        if let SourceInfoView::Original { trailing, .. } = info.view() {
            let stop = pos_usize(trailing.stop_pos());
            let text = trailing.str().as_str();
            let (b0, e0) = (pos_usize(trailing.start_pos()), stop);
            let has_nl = text.get(b0..e0).is_some_and(|t| t.contains('\n'));
            return stop == state_pos(s) && has_nl;
        }
    }
    false
}

/// `atNewLine c s`.
pub fn at_new_line(c: &ParserContext, s: &ParserState) -> bool {
    after_line_end(c, s) || consumed_line_end(s)
}

/// `unlessLineEndConsumed p`.
pub fn unless_line_end_consumed(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    if consumed_line_end(&s) {
        s
    } else {
        run(p, c, s)
    }
}

/// `optNlWs blanks`.
pub fn opt_nl_ws(blanks: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        s
    } else if get(c, i) == '\n' as u32 {
        run(blanks, c, next(s, input(c), i))
    } else {
        s
    }
}

/// `docEndWs`: the rest of the document, if it is only whitespace.
pub fn doc_end_ws(c: &ParserContext, s: ParserState) -> ParserState {
    let p = state_pos(&s);
    let end = pos_usize(input(c).end_pos());
    let text = input_str(c);
    let rest = text.as_str().get(p..end).unwrap_or("");
    if p < end
        && rest
            .chars()
            .all(|ch| matches!(ch, ' ' | '\t' | '\r' | '\n'))
    {
        set_pos(s, end)
    } else {
        s
    }
}

/// `asTokenAux trailing startPos`.
pub fn as_token_aux(
    trailing: &Closure,
    start: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let stop = state_pos(&s);
    let leading = mk_empty_substring_at(input(c), start);
    let val = input_extract(input(c), start, stop);
    let s = run(trailing, c, s);
    let trail = if has_error(&s) {
        mk_empty_substring_at(input(c), stop)
    } else {
        input_substring(input(c), stop, state_pos(&s))
    };
    push_syntax(
        s,
        Syntax::atom(original(leading, pos(start), trail, pos(stop)), val),
    )
}

/// `asTokenFn p trailing`: pushes the input `p` consumed as an atom.
pub fn as_token_fn(
    p: &Closure,
    trailing: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let start = state_pos(&s);
    let ini_sz = state_stack_size(&s);
    let s = run(p, c, s);
    if has_error(&s) {
        s
    } else {
        as_token_aux(trailing, start, c, shrink_stack(s, ini_sz))
    }
}

/// `ParserContext.currentColumn c s`.
pub fn current_column(c: &ParserContext, s: &ParserState) -> usize {
    let p = lean_calls::lean::data::position::to_position(
        input(c).file_map().clone(),
        &pos(state_pos(s)),
    );
    p.column().to_small().unwrap_or(usize::MAX)
}

/// The column of a position.
fn column_of(c: &ParserContext, p: &PosRaw) -> usize {
    let p = lean_calls::lean::data::position::to_position(input(c).file_map().clone(), p);
    p.column().to_small().unwrap_or(usize::MAX)
}

/// `checkIndent col`.
pub fn check_indent(col: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    let col = col.to_small().unwrap_or(usize::MAX);
    if current_column(c, &s) >= col {
        s
    } else {
        let p = state_pos(&s);
        mk_error_at(s, &format!("indentation at {col}"), p, None)
    }
}

/// `checkIndentGe what`.
pub fn check_indent_ge(what: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    match cacheable_of(c).saved_pos_q().get() {
        None => s,
        Some(saved) => {
            let col = column_of(c, saved);
            if current_column(c, &s) >= col {
                s
            } else {
                mk_error(
                    s,
                    &format!("{} with indentation at least {col}", what.as_str()),
                )
            }
        }
    }
}

/// `checkIndentEq what`.
pub fn check_indent_eq(what: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    match cacheable_of(c).saved_pos_q().get() {
        None => s,
        Some(saved) => {
            let col = column_of(c, saved);
            if current_column(c, &s) == col {
                s
            } else {
                mk_error(s, &format!("{} at column {col}", what.as_str()))
            }
        }
    }
}

/// `atomAt c startPos stopPos`: an atom of the input between the positions, without whitespace.
pub fn atom_at(c: &ParserContext, start: &PosRaw, stop: &PosRaw) -> Syntax {
    let (b0, e0) = (pos_usize(start), pos_usize(stop));
    Syntax::atom(
        original(
            mk_empty_substring_at(input(c), b0),
            start.clone(),
            mk_empty_substring_at(input(c), e0),
            stop.clone(),
        ),
        input_extract(input(c), b0, e0),
    )
}

/// `expectChFn ch trailingWs`: `rawFn (expectFn (· == ch) s!"'{ch}'") trailingWs`.
pub fn expect_ch_fn(ch: u32, trailing_ws: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let expected = LString::new(&format!("'{}'", char::from_u32(ch).unwrap_or('\u{fffd}')));
    let start = state_pos(&s);
    let s = {
        let i = state_pos(&s);
        if at_end(c, i) {
            mk_eoi_error(s, List::from_vec(vec![expected.clone()]))
        } else if get(c, i) == ch {
            next(s, input(c), i)
        } else {
            let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
            mk_unexpected_error(s, LString::new(&msg), List::from_vec(vec![expected]), false)
        }
    };
    if has_error(&s) {
        s
    } else {
        b::raw_aux(start, trailing_ws, c, s)
    }
}

/// Runs `p` on `c` with `savedPos?` set to `p` (`adaptCacheableContextFn ({ · with savedPos? := pos })`).
fn with_saved_pos(
    saved: Option<PosRaw>,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let cc = cacheable_of(c)
        .clone()
        .with_saved_pos_q(lean_types::Option::from_option(saved));
    run(p, &with_cacheable(c, cc), s)
}

/// `withCurrentColumn p`: `p` applied to the current column.
pub fn with_current_column(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let col = Nat::small(current_column(c, &s));
    ParserState::from_obj(p.apply3(col.into_obj(), c.clone().into_obj(), s.into_obj()))
}

/// `withPositionAt pos p`.
pub fn with_position_at(
    at: &PosRaw,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    with_saved_pos(Some(at.clone()), p, c, s)
}

/// `withPositionHere p`.
pub fn with_position_here(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let here = pos(state_pos(&s));
    with_saved_pos(Some(here), p, c, s)
}

/// `withNoPosition p`.
pub fn with_no_position(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    with_saved_pos(None, p, c, s)
}

/// `withStartPos p`: `p` applied to the starting position.
pub fn with_start_pos(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let here = pos(state_pos(&s));
    ParserState::from_obj(p.apply3(here.into_obj(), c.clone().into_obj(), s.into_obj()))
}

// ---------------------------------------------------------------------------------------------
// Part 2: errors for unterminated constructs, block starts, list markers (lines 470-690)

fn line_of(c: &ParserContext, p: &PosRaw) -> usize {
    let p = lean_calls::lean::data::position::to_position(input(c).file_map().clone(), p);
    p.line().to_small().unwrap_or(usize::MAX)
}

fn atom_val(stx: &Syntax) -> LString {
    match stx.view() {
        SyntaxView::Atom { val, .. } => val.clone(),
        _ => ls(""),
    }
}

/// `unterminatedError c openPos openStop what nameOpenerLine`.
pub fn unterminated_error(
    c: &ParserContext,
    open_pos: &PosRaw,
    open_stop: &PosRaw,
    what: &LString,
    name_opener_line: bool,
) -> lean_types::lean::parser::types::Error {
    use lean_types::lean::parser::types::{Error, ErrorApi};
    let opener = atom_at(c, open_pos, open_stop);
    let what = if name_opener_line {
        format!("{} opened on line {}", what.as_str(), line_of(c, open_pos))
    } else {
        what.as_str().to_owned()
    };
    let expected = format!("'{}'", atom_val(&opener).as_str());
    Error::mk(
        opener,
        LString::new(&format!("unterminated {what}")),
        List::from_vec(vec![LString::new(&expected)]),
    )
}

/// `unterminatedAtEnd openPos openStop what nameOpenerLine`.
pub fn unterminated_at_end(
    open_pos: &PosRaw,
    open_stop: &PosRaw,
    what: &LString,
    name_opener_line: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if at_end(c, state_pos(&s)) {
        let e = unterminated_error(c, open_pos, open_stop, what, name_opener_line);
        push_syntax(set_error(s, e), Syntax::missing())
    } else {
        s
    }
}

/// `findCharSeqEnd ictx ch pos`: the end of the run of `ch` starting at `pos`.
pub fn find_char_seq_end(
    ictx: &lean_types::lean::parser::types::InputContext,
    ch: u32,
    p: usize,
) -> usize {
    let mut p = p;
    while !input_at_end(ictx, p) && input_get(ictx, p) == ch {
        p = input_next(ictx, p);
    }
    p
}

/// `longerBackticks? c count start`.
pub fn longer_backticks(c: &ParserContext, count: usize, start: usize) -> Option<(usize, usize)> {
    let mut i = start;
    while !at_end(c, i) && get(c, i) != '\n' as u32 {
        if get(c, i) == '`' as u32 {
            let seq_stop = find_char_seq_end(input(c), '`' as u32, i);
            let n = seq_stop - i;
            if n >= count {
                return if n > count { Some((i, seq_stop)) } else { None };
            }
            i = seq_stop;
        } else {
            i = input_next(input(c), i);
        }
    }
    None
}

/// `unclosedCodeError c openPos openStop count`.
pub fn unclosed_code_error(
    c: &ParserContext,
    open_pos: &PosRaw,
    open_stop: &PosRaw,
    count: usize,
) -> lean_types::lean::parser::types::Error {
    use lean_types::lean::parser::types::{Error, ErrorApi};
    match longer_backticks(c, count, pos_usize(open_stop)) {
        Some((a, z)) => Error::mk(
            atom_at(c, &pos(a), &pos(z)),
            LString::new(&format!(
                "too many backticks: expected {count} but got {}",
                z - a
            )),
            List::nil(),
        ),
        None => unterminated_error(c, open_pos, open_stop, &ls("inline code"), false),
    }
}

/// `unterminatedDelimiterAtEnd openPos delimiter what`.
pub fn unterminated_delimiter_at_end(
    open_pos: &PosRaw,
    delimiter: &LString,
    what: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let stop = pos(pos_usize(open_pos) + delimiter.as_str().len());
    unterminated_at_end(open_pos, &stop, what, true, c, s)
}

/// `atBlockStart c s`: only spaces and nestable block markers precede the position on its line.
pub fn at_block_start(c: &ParserContext, s: &ParserState) -> bool {
    let text = input_str(c);
    let bytes = text.as_str();
    let p = state_pos(s);
    let end = pos_usize(input(c).end_pos());
    // `c.fileMap.lineStart (c.fileMap.toPosition s.pos).line`: just after the last newline before
    // the position (the file map is the input's own)
    let line_start = bytes[..p.min(bytes.len())].rfind('\n').map_or(0, |k| k + 1);
    let mut it = line_start;
    let at_end = |i: usize| i >= bytes.len();
    let ch_at = |i: usize| bytes[i..].chars().next().unwrap_or('\0');
    while it < p && !at_end(it) && it < end {
        let ch = ch_at(it);
        if ch.is_ascii_digit() {
            while !at_end(it) && ch_at(it).is_ascii_digit() && it < p {
                it += ch_at(it).len_utf8();
            }
            if at_end(it) {
                return false;
            }
            let ch = ch_at(it);
            if ch == '.' || ch == ')' {
                it += 1;
            }
        } else if matches!(ch, ' ' | '>' | '*' | '+' | '-') {
            it += 1;
        } else {
            return false;
        }
    }
    true
}

/// `onlyBlockOpeners`.
pub fn only_block_openers(c: &ParserContext, s: ParserState) -> ParserState {
    if at_block_start(c, &s) {
        s
    } else {
        let p = state_pos(&s);
        mk_error_at(
            s,
            "beginning of line or sequence of nestable block openers",
            p,
            None,
        )
    }
}

/// `nl`: `satisfyFn (· == '\n') "newline"`.
pub fn nl(c: &ParserContext, s: ParserState) -> ParserState {
    b::satisfy_fn(CharPred::Rust(|ch| ch == '\n' as u32), &ls("newline"), c, s)
}

/// `lineEnd`: a newline or the end of the input.
pub fn line_end(c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        s
    } else if get(c, i) == '\n' as u32 {
        next(s, input(c), i)
    } else {
        let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
        mk_unexpected_error(
            s,
            LString::new(&msg),
            List::from_vec(vec![ls("newline")]),
            false,
        )
    }
}

/// `pushMissing`.
pub fn push_missing(_c: &ParserContext, s: ParserState) -> ParserState {
    push_syntax(s, Syntax::missing())
}

/// `asTokenFn` over Rust parsers (`asTokenAux` with a Rust `trailing`).
fn as_token_with(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    trailing: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let start = state_pos(&s);
    let ini_sz = state_stack_size(&s);
    let s = p(c, s);
    if has_error(&s) {
        return s;
    }
    let s = shrink_stack(s, ini_sz);
    let stop = state_pos(&s);
    let leading = mk_empty_substring_at(input(c), start);
    let val = input_extract(input(c), start, stop);
    let s = trailing(c, s);
    let trail = if has_error(&s) {
        mk_empty_substring_at(input(c), stop)
    } else {
        input_substring(input(c), stop, state_pos(&s))
    };
    push_syntax(
        s,
        Syntax::atom(original(leading, pos(start), trail, pos(stop)), val),
    )
}

/// `strFn str`: the characters of `str`, as a token.
pub fn str_fn(str: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    as_token_with(
        |c, s| {
            let ini_pos = state_pos(&s);
            let ini_sz = state_stack_size(&s);
            let mut s = s;
            for ch in str.as_str().chars() {
                let msg = LString::new(&ch.to_string());
                let i = state_pos(&s);
                s = if at_end(c, i) {
                    mk_eoi_error(s, List::nil())
                } else if get(c, i) == ch as u32 {
                    next(s, input(c), i)
                } else {
                    mk_unexpected_error(s, msg, List::nil(), false)
                };
            }
            if has_error(&s) {
                mk_error_at(s, &format!("'{}'", str.as_str()), ini_pos, Some(ini_sz))
            } else {
                s
            }
        },
        skip_fn,
        c,
        s,
    )
}

fn list_marker_kind() -> Name {
    ["Lean", "Doc", "Parser", "listMarker"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, ls(s)))
}

/// `unorderedListMarker type trailing`: `*`, `-` or `+` as a `listMarker` token.
pub fn unordered_list_marker(
    ty: u8,
    trailing: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ch = match ty {
        0 => '*',
        1 => '-',
        _ => '+',
    } as u32;
    let ini_sz = state_stack_size(&s);
    let s = as_token_with(
        |c, s| b::ch_fn(ch, false, c, s),
        |c, s| run(trailing, c, s),
        c,
        s,
    );
    mk_node(s, list_marker_kind(), ini_sz)
}

/// `orderedListMarker type trailing`: digits and `.` or `)` as a `listMarker` token.
pub fn ordered_list_marker(
    ty: u8,
    trailing: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ch = if ty == 0 { '.' } else { ')' } as u32;
    let ini_sz = state_stack_size(&s);
    let s = as_token_with(
        |c, s| {
            let s = b::take_while1_fn(
                CharPred::Rust(|ch| (0x30..=0x39).contains(&ch)),
                &ls("digits"),
                c,
                s,
            );
            if has_error(&s) {
                s
            } else {
                b::ch_fn(ch, false, c, s)
            }
        },
        |c, s| run(trailing, c, s),
        c,
        s,
    );
    mk_node(s, list_marker_kind(), ini_sz)
}

/// Runs `alts` as `atomicFn' a₁ <|> atomicFn' a₂ <|> …` (`orelseFn`), then the whole atomically
/// (`unorderedMarkersFn`, `numberingFn`).
fn atomic_alternatives(alts: Vec<Closure>, c: &ParserContext, s: ParserState) -> ParserState {
    fn chain(mut alts: Vec<Closure>) -> Closure {
        let first = alts.remove(0);
        let atomic_first = Closure::from_fn(2, move |args| {
            let c = ParserContext::from_obj(args[0].clone());
            let s = ParserState::from_obj(args[1].clone());
            atomic_fn_prime(&first, &c, s).into_obj()
        });
        if alts.is_empty() {
            atomic_first
        } else {
            let rest = chain(alts);
            Closure::from_fn(2, move |args| {
                let c = ParserContext::from_obj(args[0].clone());
                let s = ParserState::from_obj(args[1].clone());
                b::orelse_fn(&atomic_first, &rest, &c, s).into_obj()
            })
        }
    }
    atomic_fn_prime(&chain(alts), c, s)
}

fn marker_closure(ordered: bool, ty: u8) -> Closure {
    Closure::from_fn(2, move |args| {
        let c = ParserContext::from_obj(args[0].clone());
        let s = ParserState::from_obj(args[1].clone());
        let skip = Closure::from_fn(2, |a| a[1].clone());
        if ordered {
            ordered_list_marker(ty, &skip, &c, s).into_obj()
        } else {
            unordered_list_marker(ty, &skip, &c, s).into_obj()
        }
    })
}

/// `unorderedMarkersFn`: `*`, `-` or `+`.
pub fn unordered_markers_fn(c: &ParserContext, s: ParserState) -> ParserState {
    atomic_alternatives((0..3).map(|t| marker_closure(false, t)).collect(), c, s)
}

/// `numberingFn`: digits and `.` or `)`.
pub fn numbering_fn(c: &ParserContext, s: ParserState) -> ParserState {
    atomic_alternatives((0..2).map(|t| marker_closure(true, t)).collect(), c, s)
}

// ---------------------------------------------------------------------------------------------
// Part 3: inline text characters, block openers, values, skipping and recovery (lines 690-900)

fn doc_name(parts: &[&str]) -> Name {
    ["Lean", "Doc", "Parser"]
        .iter()
        .chain(parts.iter())
        .fold(Name::anonymous(), |p, s| Name::str(p, ls(s)))
}

/// A Lean closure over a Rust parser function (internal alternatives of the combinators below;
/// these closures never leave the function that builds them).
fn rs(f: impl Fn(&ParserContext, ParserState) -> ParserState + 'static) -> Closure {
    Closure::from_fn(2, move |args| {
        let c = ParserContext::from_obj(args[0].clone());
        let s = ParserState::from_obj(args[1].clone());
        f(&c, s).into_obj()
    })
}

/// `inlineTextCharFn`: one character of inline text, with escapes and the lookahead for
/// characters that begin other inlines.
pub fn inline_text_char_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        return mk_eoi_error(s, List::nil());
    }
    let curr = get(c, i);
    let ch = char::from_u32(curr).unwrap_or('\u{fffd}');
    match ch {
        '\\' => {
            let s = next(s, input(c), i);
            let i = state_pos(&s);
            if at_end(c, i) {
                mk_eoi_error(s, List::nil())
            } else {
                next(s, input(c), i)
            }
        }
        '\n' => mk_unexpected_error_at(s, "unexpected newline", i),
        '*' | '_' | '[' | ']' | '{' | '}' | '`' => mk_unexpected_error(
            set_pos(s, i),
            LString::new(&format!("unexpected '{ch}' (use '\\{ch}' to escape)")),
            List::from_vec(vec![ls("text")]),
            false,
        ),
        '!' => {
            let s = next(s, input(c), i);
            let j = state_pos(&s);
            if !at_end(c, j) && get(c, j) == '[' as u32 {
                mk_unexpected_error_at(s, "![", i)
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
                mk_unexpected_error_at(s, "$`", i)
            } else if get(c, j) == '$' as u32 {
                let s = next(s, input(c), j);
                let k = state_pos(&s);
                if !at_end(c, k) && get(c, k) == '`' as u32 {
                    mk_unexpected_error_at(s, "$$`", i)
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

fn then(
    p: impl Fn(&ParserContext, ParserState) -> ParserState + 'static,
    q: impl Fn(&ParserContext, ParserState) -> ParserState + 'static,
) -> impl Fn(&ParserContext, ParserState) -> ParserState + 'static {
    move |c, s| {
        let s = p(c, s);
        if has_error(&s) { s } else { q(c, s) }
    }
}

fn atomic(p: impl Fn(&ParserContext, ParserState) -> ParserState + 'static) -> Closure {
    let p = rs(p);
    rs(move |c, s| atomic_fn_prime(&p, c, s))
}

/// `p₁ <|> p₂ <|> …` (`orelseFn`, right-nested).
fn alternatives(mut alts: Vec<Closure>, c: &ParserContext, s: ParserState) -> ParserState {
    let last = alts.pop().expect("at least one alternative");
    let chain = alts.into_iter().rev().fold(last, |rest, p| {
        rs(move |c, s| b::orelse_fn(&p, &rest, c, s))
    });
    run(&chain, c, s)
}

/// `blockOpenerFn`: the markers that open a block.
pub fn block_opener_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let body = rs(|c, s| {
        let s = eat_spaces(c, s);
        if has_error(&s) {
            return s;
        }
        let space = |c: &ParserContext, s| b::ch_fn(' ' as u32, false, c, s);
        let alts = vec![
            atomic(then(unordered_markers_fn, space)),
            atomic(then(numbering_fn, space)),
            atomic(|c, s| str_fn(&ls(": "), c, s)),
            atomic(|c, s| {
                let colon = rs(|c, s| b::ch_fn(':' as u32, false, c, s));
                at_least_fn(&Nat::small(3), &colon, c, s)
            }),
            atomic(|c, s| {
                let tick = rs(|c, s| b::ch_fn('`' as u32, false, c, s));
                at_least_fn(&Nat::small(3), &tick, c, s)
            }),
            atomic(|c, s| str_fn(&ls("%%%"), c, s)),
            atomic(|c, s| b::ch_fn('>' as u32, false, c, s)),
        ];
        alternatives(alts, c, s)
    });
    atomic_fn_prime(&body, c, s)
}

/// `lineContinues c s`: the next line continues the current block.
pub fn line_continues(c: &ParserContext, s: &ParserState) -> bool {
    let mut s = s.clone();
    let i = state_pos(&s);
    if at_end(c, i) || get(c, i) != '\n' as u32 {
        return false;
    }
    s = next(s, input(c), i);
    loop {
        let i = state_pos(&s);
        if at_end(c, i) {
            return true;
        } else if get(c, i) == ' ' as u32 {
            s = next(s, input(c), i);
        } else if get(c, i) == '\n' as u32 {
            return false;
        } else {
            break;
        }
    }
    has_error(&block_opener_fn(c, s))
}

/// `blockTailWs allowNewlines`.
pub fn block_tail_ws(allow_newlines: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) || get(c, i) != '\n' as u32 {
        s
    } else if allow_newlines && line_continues(c, &s) {
        s
    } else {
        line_tail_ws_fn(c, s)
    }
}

/// `valFn.onOneLine startPos`.
fn on_one_line(start: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let mut i = start;
    while i < state_pos(&s) {
        if get(c, i) == '\n' as u32 {
            let p = state_pos(&s);
            return mk_unexpected_token_error(s, "a string argument on one line", p);
        }
        i = input_next(input(c), i);
    }
    s
}

/// `valFn trailing`: a string, identifier or number argument value.
pub fn val_fn(trailing: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let p = state_pos(&s);
    if at_end(c, p) {
        return mk_eoi_error(s, List::nil());
    }
    let ch = get(c, p);
    let i = state_stack_size(&s);
    let finish = |s: ParserState| {
        if has_error(&s) {
            s
        } else {
            with_trailing(trailing, c, s)
        }
    };
    if ch == '"' as u32 {
        let s = b::str_lit_fn_aux(p, false, c, next(s, input(c), p));
        let s = finish(if has_error(&s) {
            s
        } else {
            on_one_line(p, c, s)
        });
        mk_node(s, doc_name(&["ArgVal", "str"]), i)
    } else if b::is_id_first(ch) || b::is_id_begin_escape(ch) {
        let s = finish(b::raw_ident_fn(false, c, s));
        mk_node(s, doc_name(&["ArgVal", "ident"]), i)
    } else if (0x30..=0x39).contains(&ch) {
        let s = finish(b::number_fn_aux(false, c, s));
        mk_node(s, doc_name(&["ArgVal", "num"]), i)
    } else {
        mk_error(s, "identifier, string, or number")
    }
}

/// `withCurrentStackSize p`.
pub fn with_current_stack_size(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let n = Nat::small(state_stack_size(&s));
    ParserState::from_obj(p.apply3(n.into_obj(), c.clone().into_obj(), s.into_obj()))
}

/// `skipChFn ch`: `expectFn (· == ch) s!"'{ch}'"`.
pub fn skip_ch_fn(ch: u32, c: &ParserContext, s: ParserState) -> ParserState {
    let expected = LString::new(&format!("'{}'", char::from_u32(ch).unwrap_or('\u{fffd}')));
    let i = state_pos(&s);
    if at_end(c, i) {
        mk_eoi_error(s, List::from_vec(vec![expected]))
    } else if get(c, i) == ch {
        next(s, input(c), i)
    } else {
        let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
        mk_unexpected_error(s, LString::new(&msg), List::from_vec(vec![expected]), false)
    }
}

/// `skipToNewline`.
pub fn skip_to_newline(c: &ParserContext, s: ParserState) -> ParserState {
    b::take_until_fn(CharPred::Rust(|ch| ch == '\n' as u32), c, s)
}

/// `skipRestOfLine`: `skipToNewline >> (eoiFn <|> nl)`.
pub fn skip_rest_of_line(c: &ParserContext, s: ParserState) -> ParserState {
    let s = skip_to_newline(c, s);
    if has_error(&s) {
        return s;
    }
    alternatives(vec![rs(b::eoi_fn), rs(nl)], c, s)
}

/// `skipBlock.nonEmptyLine`.
fn non_empty_line(c: &ParserContext, s: ParserState) -> ParserState {
    let body = rs(|c, s| {
        let s = b::ch_fn('\n' as u32, false, c, s);
        if has_error(&s) {
            return s;
        }
        let s = b::take_while_fn(
            CharPred::Rust(|ch| ch != '\n' as u32 && b::is_whitespace(ch)),
            c,
            s,
        );
        if has_error(&s) {
            return s;
        }
        let s = b::satisfy_fn(
            CharPred::Rust(|ch| !b::is_whitespace(ch)),
            &ls("non-whitespace"),
            c,
            s,
        );
        if has_error(&s) {
            return s;
        }
        skip_to_newline(c, s)
    });
    atomic_fn_prime(&body, c, s)
}

/// `skipBlock`: the rest of the line and the non-empty lines after it.
pub fn skip_block(c: &ParserContext, s: ParserState) -> ParserState {
    let s = skip_to_newline(c, s);
    if has_error(&s) {
        return s;
    }
    let s = b::many_fn(&rs(non_empty_line), c, s);
    if has_error(&s) {
        return s;
    }
    b::take_while_fn(CharPred::Rust(|ch| ch == '\n' as u32), c, s)
}

/// `recoverPendingError recover`.
pub fn recover_pending_error(recover: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let Some(msg) = s.error_msg().get().cloned() else {
        return s;
    };
    let err_pos = s.pos().clone();
    let cleared = s.clone().with_error_msg(lean_types::Option::none());
    let s2 = run(recover, c, cleared);
    if has_error(&s2) {
        return s;
    }
    let entry = Prod::new(err_pos, Prod::new(s2.stx_stack().clone(), msg));
    let errs = s.recovered_errors().clone().push(entry);
    s.with_pos(s2.pos().clone())
        .with_error_msg(lean_types::Option::none())
        .with_stx_stack(s2.stx_stack().clone())
        .with_recovered_errors(errs)
}

/// `recoverAtErrPos p recover`.
pub fn recover_at_err_pos(
    p: &Closure,
    recover: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = run(p, c, s);
    recover_pending_error(recover, c, s)
}

/// `recoverBlockAtErrPos p`: recovers by skipping the block.
pub fn recover_block_at_err_pos(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    recover_at_err_pos(p, &rs(|c, s| ignore_with(skip_block, c, s)), c, s)
}

fn ignore_with(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    shrink_stack(p(c, s), ini_sz)
}

/// `recoverWsAtErrPos p`: recovers up to a space or newline.
pub fn recover_ws_at_err_pos(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let rec = rs(|c, s| {
        ignore_with(
            |c, s| {
                b::take_until_fn(
                    CharPred::Rust(|ch| ch == ' ' as u32 || ch == '\n' as u32),
                    c,
                    s,
                )
            },
            c,
            s,
        )
    });
    recover_at_err_pos(p, &rec, c, s)
}

/// `recoverNonSpaceAtErrPos p`.
pub fn recover_non_space_at_err_pos(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let rec = rs(move |c, s| {
        let s = ignore_with(
            |c, s| b::take_until_fn(CharPred::Rust(|ch| ch != ' ' as u32), c, s),
            c,
            s,
        );
        if has_error(&s) {
            s
        } else {
            shrink_stack(s, ini_sz)
        }
    });
    recover_at_err_pos(p, &rec, c, s)
}

/// `recoverEol p`: `recoverFn p fun _ => ignoreFn skipToNewline`.
pub fn recover_eol(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let rec = Closure::from_fn(3, |args| {
        let c = ParserContext::from_obj(args[1].clone());
        let s = ParserState::from_obj(args[2].clone());
        ignore_with(skip_to_newline, &c, s).into_obj()
    });
    b::recover_fn(p, &rec, c, s)
}

/// `recoverEolAtErrPos p`.
pub fn recover_eol_at_err_pos(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    recover_at_err_pos(p, &rs(|c, s| ignore_with(skip_to_newline, c, s)), c, s)
}

/// `recoverLineAtErrPos p`.
pub fn recover_line_at_err_pos(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    recover_at_err_pos(p, &rs(|c, s| ignore_with(skip_rest_of_line, c, s)), c, s)
}

/// `closeRefNameWith closer`.
pub fn close_ref_name_with(closer: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    let cut_short = !at_end(c, i) && {
        let ch = get(c, i);
        !(ch == ']' as u32 || ch == '\n' as u32)
    };
    if cut_short {
        mk_error(s, "a character other than '^', '[', '\\', or a tab")
    } else {
        str_fn(closer, c, s)
    }
}

/// `closeRefName`: `closeRefNameWith "]"`.
pub fn close_ref_name(c: &ParserContext, s: ParserState) -> ParserState {
    close_ref_name_with(&ls("]"), c, s)
}

/// `valFn.onOneLine` (entry).
pub fn on_one_line_entry(start: usize, c: &ParserContext, s: ParserState) -> ParserState {
    on_one_line(start, c, s)
}

/// `skipBlock.nonEmptyLine` (entry).
pub fn non_empty_line_entry(c: &ParserContext, s: ParserState) -> ParserState {
    non_empty_line(c, s)
}

// ---------------------------------------------------------------------------------------------
// Part 4: argument recovery, arguments, names and arguments, inline helpers (lines 900-1060)

/// `recoverArgAtErrPos closes p`.
pub fn recover_arg_at_err_pos(
    closes: &Closure,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let closes = closes.clone();
    let rec = rs(move |c, s| {
        let closes = closes.clone();
        ignore_with(
            move |c, s| {
                b::take_until_fn(
                    CharPred::Lean(&rs_char_pred(move |ch| {
                        ch == ' ' as u32 || ch == '\n' as u32 || pred_holds(&closes, ch)
                    })),
                    c,
                    s,
                )
            },
            c,
            s,
        )
    });
    recover_at_err_pos(p, &rec, c, s)
}

fn pred_holds(p: &Closure, ch: u32) -> bool {
    p.apply1(lean_obj::Obj::boxed(ch as usize)).unbox() == Some(1)
}

/// A `Char → Bool` closure over a Rust predicate.
fn rs_char_pred(f: impl Fn(u32) -> bool + 'static) -> Closure {
    Closure::from_fn(1, move |args| {
        let ch = args[0].unbox().unwrap_or(0) as u32;
        lean_obj::Obj::boxed(f(ch) as usize)
    })
}

/// `recoverEolWithAtErrPos stxs p`.
pub fn recover_eol_with_at_err_pos(
    stxs: &LArray<Syntax>,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = run(p, c, s);
    let Some(msg) = s.error_msg().get().cloned() else {
        return s;
    };
    let err_pos = s.pos().clone();
    let s2 = ignore_with(
        skip_to_newline,
        c,
        s.clone().with_error_msg(lean_types::Option::none()),
    );
    if has_error(&s2) {
        return s;
    }
    let s2 = stxs
        .iter()
        .fold(shrink_stack(s2, ini_sz), |s, x| push_syntax(s, x.clone()));
    let entry = Prod::new(err_pos, Prod::new(s2.stx_stack().clone(), msg));
    let errs = s.recovered_errors().clone().push(entry);
    s2.with_recovered_errors(errs)
}

/// `recoverSkip p`: `recoverFn p fun _ => skipFn`.
pub fn recover_skip(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let rec = Closure::from_fn(3, |args| args[2].clone());
    b::recover_fn(p, &rec, c, s)
}

/// `recoverHereWith stxs p`: on an error, back to the start with `stxs` pushed.
pub fn recover_here_with(
    stxs: &LArray<Syntax>,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    use lean_types::lean::parser::basic::{RecoveryContext, RecoveryContextApi};
    let stxs = stxs.clone();
    let rec = Closure::from_fn(3, move |args| {
        let rctx = RecoveryContext::from_obj(args[0].clone());
        let s = ParserState::from_obj(args[2].clone());
        let (sz, p0) = (
            rctx.initial_size().to_small().unwrap_or(0),
            pos_usize(rctx.initial_pos()),
        );
        stxs.iter()
            .fold(restore(s, sz, p0), |s, x| push_syntax(s, x.clone()))
            .into_obj()
    });
    b::recover_fn(p, &rec, c, s)
}

/// `argEndWs`: `eatSpaces`.
pub fn arg_end_ws(c: &ParserContext, s: ParserState) -> ParserState {
    eat_spaces(c, s)
}

fn arg_kind(k: &str) -> Name {
    doc_name(&["Arg", k])
}

fn mk_node_at(
    k: Name,
    ini_sz: usize,
) -> impl Fn(&ParserContext, ParserState) -> ParserState + 'static {
    move |_c, s| mk_node(s, k.clone(), ini_sz)
}

/// `argFn.noSpace`.
fn no_space(c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if !at_end(c, i) && get(c, i) == ' ' as u32 {
        mk_error(s, "no space before")
    } else {
        s
    }
}

/// `argFn.flagName`.
fn flag_name(c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = state_pos(&s);
    let s = b::raw_ident_fn(false, c, s);
    if has_error(&s) && state_pos(&s) == ini_pos {
        set_error(s, error_expected(List::from_vec(vec![ls("flag name")])))
    } else {
        s
    }
}

fn str_token(str: &'static str) -> impl Fn(&ParserContext, ParserState) -> ParserState + 'static {
    move |c, s| str_fn(&ls(str), c, s)
}

/// `argFn.flag tail`: `+name` or `-name`.
fn flag(tail: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let one = |sign: &'static str, kind: &'static str| {
        rs(move |c, s| {
            let ini_sz = state_stack_size(&s);
            let s = as_token_with(str_token(sign), skip_fn, c, s);
            let s = if has_error(&s) {
                s
            } else {
                recover_non_space_at_err_pos(&rs(no_space), c, s)
            };
            let s = if has_error(&s) {
                s
            } else {
                recover_ws_at_err_pos(&rs(flag_name), c, s)
            };
            mk_node(s, arg_kind(kind), ini_sz)
        })
    };
    let s = alternatives(vec![one("+", "flag_on"), one("-", "flag_off")], c, s);
    if has_error(&s) {
        s
    } else {
        with_trailing(tail, c, s)
    }
}

/// `argFn.potentiallyNamed iniSz`.
fn potentially_named(
    tail: &Closure,
    ini_sz: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = atomic_fn_prime(&rs(|c, s| b::raw_ident_fn(false, c, s)), c, s);
    if has_error(&s) {
        return s;
    }
    let s = with_trailing(&rs(eat_spaces), c, s);
    if has_error(&s) {
        return s;
    }
    let (t1, t2) = (tail.clone(), tail.clone());
    let named = rs(move |c, s| {
        let s = atomic_fn_prime(
            &rs(|c, s| as_token_with(str_token(":="), eat_spaces, c, s)),
            c,
            s,
        );
        if has_error(&s) {
            return s;
        }
        let t1 = t1.clone();
        let s = val_fn(
            &rs(move |c, s| {
                then(eat_spaces, {
                    let t = t1.clone();
                    move |c, s| run(&t, c, s)
                })(c, s)
            }),
            c,
            s,
        );
        if has_error(&s) {
            return s;
        }
        mk_node(s, arg_kind("named_no_paren"), ini_sz)
    });
    let anon = rs(move |c, s| {
        let s = mk_node(s, doc_name(&["ArgVal", "ident"]), ini_sz);
        let s = mk_node(s, arg_kind("anon"), ini_sz);
        with_trailing(&t2, c, s)
    });
    alternatives(vec![named, anon], c, s)
}

/// `argFn.recovering closes iniSz p`.
fn recovering(
    closes: &Closure,
    ini_sz: usize,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = recover_arg_at_err_pos(closes, p, c, s);
    if has_error(&s) {
        s
    } else {
        ws_fallback(&rs(eat_spaces), ini_sz, c, s)
    }
}

/// `argFn.withParens iniSz`: `(name := value)`.
fn with_parens(
    tail: &Closure,
    closes: &Closure,
    ini_sz: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let closes2 = closes.clone();
    let in_parens = rs_char_pred(move |ch| ch == ')' as u32 || pred_holds(&closes2, ch));
    let s = atomic_fn_prime(
        &rs(|c, s| as_token_with(str_token("("), eat_spaces, c, s)),
        c,
        s,
    );
    if has_error(&s) {
        return s;
    }
    let name = rs(|c, s| {
        let ini = state_pos(&s);
        let s = b::raw_ident_fn(false, c, s);
        if has_error(&s) && state_pos(&s) == ini {
            set_error(s, error_expected(List::from_vec(vec![ls("argument name")])))
        } else {
            s
        }
    });
    let s = recovering(&in_parens, ini_sz, &name, c, s);
    if has_error(&s) {
        return s;
    }
    let s = recovering(
        &in_parens,
        ini_sz,
        &rs(|c, s| as_token_with(str_token(":="), skip_fn, c, s)),
        c,
        s,
    );
    if has_error(&s) {
        return s;
    }
    let s = recovering(
        &in_parens,
        ini_sz,
        &rs(|c, s| val_fn(&rs(skip_fn), c, s)),
        c,
        s,
    );
    if has_error(&s) {
        return s;
    }
    let s = recover_eol_at_err_pos(
        &rs(|c, s| as_token_with(str_token(")"), skip_fn, c, s)),
        c,
        s,
    );
    if has_error(&s) {
        return s;
    }
    let t = tail.clone();
    let s = ws_fallback(
        &rs(move |c, s| {
            then(eat_spaces, {
                let t = t.clone();
                move |c, s| run(&t, c, s)
            })(c, s)
        }),
        ini_sz,
        c,
        s,
    );
    if has_error(&s) {
        return s;
    }
    mk_node(s, arg_kind("named"), ini_sz)
}

/// `argFn tail closes`: a flag, a parenthesized named argument, a named or anonymous argument.
pub fn arg_fn(tail: &Closure, closes: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let (t1, t2, t3, t4, cl1) = (
        tail.clone(),
        tail.clone(),
        tail.clone(),
        tail.clone(),
        closes.clone(),
    );
    let alts = vec![
        rs(move |c, s| flag(&t1, c, s)),
        rs(move |c, s| with_parens(&t2, &cl1, ini_sz, c, s)),
        rs(move |c, s| potentially_named(&t3, ini_sz, c, s)),
        rs(move |c, s| {
            let s = val_fn(&t4, c, s);
            if has_error(&s) {
                s
            } else {
                mk_node_at(arg_kind("anon"), ini_sz)(c, s)
            }
        }),
    ];
    alternatives(alts, c, s)
}

/// `guardSameLine`.
pub fn guard_same_line(c: &ParserContext, s: ParserState) -> ParserState {
    if at_new_line(c, &s) {
        mk_error(s, "argument on the same line")
    } else {
        s
    }
}

/// `nameArgWhitespace`.
pub fn name_arg_whitespace(c: &ParserContext, s: ParserState) -> ParserState {
    if at_new_line(c, &s) {
        s
    } else {
        eat_spaces(c, s)
    }
}

/// `argsFn tail closes`: arguments on the same line, separated by spaces.
pub fn args_fn(tail: &Closure, closes: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let base = state_stack_size(&s);
    let (t, cl) = (tail.clone(), closes.clone());
    let p = rs(move |c, s| {
        let s = guard_same_line(c, s);
        if has_error(&s) {
            s
        } else {
            arg_fn(&t, &cl, c, s)
        }
    });
    let sep = rs(move |c, s| {
        let s = guard_same_line(c, s);
        if has_error(&s) {
            s
        } else {
            ws_fallback(&rs(eat_spaces), base, c, s)
        }
    });
    b::sep_by_fn(true, &p, &sep, c, s)
}

/// `refNameFn description`.
pub fn ref_name_fn(description: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    let d = description.clone();
    let p = rs(move |c, s| b::satisfy_fn(CharPred::Rust(is_ref_name_char), &d, c, s));
    let ini = state_pos(&s);
    let s = b::many1_fn(&p, c, s);
    if has_error(&s) && state_pos(&s) == ini {
        set_error(s, error_expected(List::from_vec(vec![description.clone()])))
    } else {
        s
    }
}

/// `nameAndArgsFn tail closes`.
pub fn name_and_args_fn(
    tail: &Closure,
    closes: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let base = state_stack_size(&s);
    let s = name_arg_whitespace(c, s);
    if has_error(&s) {
        return s;
    }
    let s = guard_same_line(c, s);
    if has_error(&s) {
        return s;
    }
    let ini = state_pos(&s);
    let s = b::raw_ident_fn(false, c, s);
    let s = if has_error(&s) && state_pos(&s) == ini {
        set_error(s, error_expected(List::from_vec(vec![ls("identifier")])))
    } else {
        s
    };
    if has_error(&s) {
        return s;
    }
    let s = with_trailing(tail, c, s);
    if has_error(&s) {
        return s;
    }
    let s = ws_fallback(&rs(name_arg_whitespace), base, c, s);
    if has_error(&s) {
        return s;
    }
    args_fn(tail, closes, c, s)
}

/// `newlineOrUnexpected msg`.
pub fn newline_or_unexpected(msg: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        mk_eoi_error(s, List::nil())
    } else if get(c, i) == '\n' as u32 {
        next(s, input(c), i)
    } else {
        let m = format!("unexpected {}", describe_char(get(c, i)).as_str());
        mk_unexpected_error(
            s,
            LString::new(&m),
            List::from_vec(vec![msg.clone()]),
            false,
        )
    }
}

/// Entries for `argFn`'s local definitions.
pub mod arg_parts {
    use super::*;
    /// `argFn.flag tail`.
    pub fn flag(tail: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
        super::flag(tail, c, s)
    }
    /// `argFn.flagName`.
    pub fn flag_name(c: &ParserContext, s: ParserState) -> ParserState {
        super::flag_name(c, s)
    }
    /// `argFn.noSpace`.
    pub fn no_space(c: &ParserContext, s: ParserState) -> ParserState {
        super::no_space(c, s)
    }
    /// `argFn.potentiallyNamed tail iniSz`.
    pub fn potentially_named(
        tail: &Closure,
        ini_sz: usize,
        c: &ParserContext,
        s: ParserState,
    ) -> ParserState {
        super::potentially_named(tail, ini_sz, c, s)
    }
    /// `argFn.recovering closes iniSz p`.
    pub fn recovering(
        closes: &Closure,
        ini_sz: usize,
        p: &Closure,
        c: &ParserContext,
        s: ParserState,
    ) -> ParserState {
        super::recovering(closes, ini_sz, p, c, s)
    }
    /// `argFn.withParens tail closes iniSz`.
    pub fn with_parens(
        tail: &Closure,
        closes: &Closure,
        ini_sz: usize,
        c: &ParserContext,
        s: ParserState,
    ) -> ParserState {
        super::with_parens(tail, closes, ini_sz, c, s)
    }
}
