//! Port of Lean v4.36.0's `src/Lean/DocString/Parser.lean` (Verso docstring parser; Copyright
//! Lean FRO, LLC, Apache 2.0) on lean-obj's safe API: the parser functions over `ParserContext`
//! and `ParserState`, as the rest of slean-parser's safe port. Part 1: the combinators and
//! whitespace helpers (`atomicFn'` … `atomAt`).

#![forbid(unsafe_code)]

use super::basic::{self as b, CharPred};
use super::types::*;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, Nat, Value};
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
    // The size only: a clone of the stack (a shadowed binding lives to the end of the block)
    // would keep it shared while `p` runs, and each push of `p` would copy it (spec 024 FR12).
    let ini_sz = state_stack_size(&s);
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
                true,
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
            true,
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
                true,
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
        mk_unexpected_error(s, error_msg.clone(), List::nil(), true)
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
        let info = slean_init::core_data::init::meta::defs::syntax_get_tail_info(&stack_get(st, i));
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
    let p =
        crate::data::data::position::to_position(input(c).file_map().clone(), &pos(state_pos(s)));
    p.column().to_small().unwrap_or(usize::MAX)
}

/// The column of a position.
fn column_of(c: &ParserContext, p: &PosRaw) -> usize {
    let p = crate::data::data::position::to_position(input(c).file_map().clone(), p);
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
            mk_unexpected_error(s, LString::new(&msg), List::from_vec(vec![expected]), true)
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
    let p = crate::data::data::position::to_position(input(c).file_map().clone(), p);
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
            true,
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
                    mk_unexpected_error(s, msg, List::nil(), true)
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
        let atomic_first = Closure::from_fn_local(2, move |args| {
            let c = ParserContext::from_obj(args[0].clone());
            let s = ParserState::from_obj(args[1].clone());
            atomic_fn_prime(&first, &c, s).into_obj()
        });
        if alts.is_empty() {
            atomic_first
        } else {
            let rest = chain(alts);
            Closure::from_fn_local(2, move |args| {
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
    Closure::from_fn_local(2, move |args| {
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
            true,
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

/// `skipChFn ch`: `expectFn (· == ch) s!"'{ch}'"` (v4.35 and earlier: `satisfyFn (· == ch) ch.toString`,
/// which expects nothing and reports the character itself as unexpected).
pub fn skip_ch_fn(ch: u32, c: &ParserContext, s: ParserState) -> ParserState {
    if slean_version::LEAN_MINOR < 36 {
        let i = state_pos(&s);
        return if at_end(c, i) {
            mk_eoi_error(s, List::nil())
        } else if get(c, i) == ch {
            next(s, input(c), i)
        } else {
            let msg = char::from_u32(ch).unwrap_or('\u{fffd}').to_string();
            mk_unexpected_error(s, LString::new(&msg), List::nil(), true)
        };
    }
    let expected = LString::new(&format!("'{}'", char::from_u32(ch).unwrap_or('\u{fffd}')));
    let i = state_pos(&s);
    if at_end(c, i) {
        mk_eoi_error(s, List::from_vec(vec![expected]))
    } else if get(c, i) == ch {
        next(s, input(c), i)
    } else {
        let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
        mk_unexpected_error(s, LString::new(&msg), List::from_vec(vec![expected]), true)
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
    Closure::from_fn_local(1, move |args| {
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
    let rec = Closure::from_fn_local(3, move |args| {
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
        // v4.35 and earlier name the character itself, quoted
        let m = if slean_version::LEAN_MINOR < 36 {
            format!(
                "unexpected '{}'",
                char::from_u32(get(c, i)).unwrap_or('\u{fffd}')
            )
        } else {
            format!("unexpected {}", describe_char(get(c, i)).as_str())
        };
        mk_unexpected_error(s, LString::new(&m), List::from_vec(vec![msg.clone()]), true)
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

// ---------------------------------------------------------------------------------------------
// Part 5: the inline parsers (lines 270-318 and 1060-1385)

use lean_types::lean::doc_string::parser::{InlineCtxt, InlineCtxtApi};

fn ok_then(s: ParserState, f: impl FnOnce(ParserState) -> ParserState) -> ParserState {
    if has_error(&s) { s } else { f(s) }
}

/// `codeBoundarySpacesToWs`: the boundary spaces of the inline code on top of the stack become
/// the delimiters' trailing whitespace.
pub fn code_boundary_spaces_to_ws(c: &ParserContext, s: ParserState) -> ParserState {
    let code_kind = super::doc_syntax::verso_code_kind().clone();
    let line_kind = super::doc_syntax::verso_code_line_kind().clone();
    let top = stack_back(s.stx_stack());
    let parts = match top.view() {
        SyntaxView::Node { info, kind, args } if *kind == code_kind && args.len() == 1 => {
            match args.iter().next().map(|a| a.view()) {
                Some(SyntaxView::Node {
                    info: info2,
                    kind: k2,
                    args: lines,
                }) if *k2 == null_kind() => Some((
                    info.clone(),
                    info2.clone(),
                    lines.iter().cloned().collect::<Vec<_>>(),
                )),
                _ => None,
            }
        }
        _ => None,
    };
    let Some((info, info2, lines)) = parts else {
        let msg = format!(
            "internal error: expected inline code content on stack top, got {}",
            slean_init::core_data::init::data::format::basic::pretty(
                slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    top.clone(),
                    lean_types::Option::none(),
                    false
                ),
                slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                Nat::small(0),
                Nat::small(0),
            )
            .as_str()
        );
        return mk_error(s, &msg);
    };
    let text: String = lines
        .iter()
        .map(|l| {
            slean_init::core_data::init::meta::defs::syntax_is_lit_q(&line_kind, l)
                .get()
                .map(|x| x.as_str().to_owned())
                .unwrap_or_default()
        })
        .collect();
    if !crate::parser::safe::doc_syntax::entries::verso_code_boundary_spaces(LString::new(&text)) {
        return s;
    }
    let original_line = |l: &Syntax| match l.view() {
        SyntaxView::Node { kind, args, .. } if *kind == line_kind && args.len() == 1 => matches!(
            args.iter().next().map(|a| a.view()),
            Some(SyntaxView::Atom { info, .. }) if matches!(info.view(), SourceInfoView::Original { .. })
        ),
        _ => false,
    };
    if !lines.iter().all(original_line) {
        return mk_error(
            s,
            "internal error: expected code lines with original source info",
        );
    }
    let line_start = |l: &Syntax| -> Option<usize> {
        match l.view() {
            SyntaxView::Node { args, .. } if args.len() == 1 => {
                match args.iter().next().map(|a| a.view()) {
                    Some(SyntaxView::Atom { info, .. }) => match info.view() {
                        SourceInfoView::Original { pos: p, .. } => Some(pos_usize(p)),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let drop_first = |l: &Syntax| -> Syntax {
        if let SyntaxView::Node { info, kind, args } = l.view() {
            if args.len() == 1 {
                if let Some(SyntaxView::Atom { info: ai, val }) =
                    args.iter().next().map(|a| a.view())
                {
                    if let SourceInfoView::Original {
                        leading,
                        pos: start,
                        trailing,
                        end_pos,
                    } = ai.view()
                    {
                        let st1 = pos(pos_usize(start) + 1);
                        let lead =
                            SubstringRaw::mk(leading.str().clone(), st1.clone(), st1.clone());
                        let v: String = val.as_str().chars().skip(1).collect();
                        let atom = Syntax::atom(
                            original(lead, st1, trailing.clone(), end_pos.clone()),
                            LString::new(&v),
                        );
                        return Syntax::node(
                            info.clone(),
                            kind.clone(),
                            LArray::from_vec(vec![atom]),
                        );
                    }
                }
            }
        }
        l.clone()
    };
    let drop_last = |l: &Syntax| -> Syntax {
        if let SyntaxView::Node { info, kind, args } = l.view() {
            if args.len() == 1 {
                if let Some(SyntaxView::Atom { info: ai, val }) =
                    args.iter().next().map(|a| a.view())
                {
                    if let SourceInfoView::Original {
                        leading,
                        pos: start,
                        trailing,
                        end_pos,
                    } = ai.view()
                    {
                        let tstart = pos(pos_usize(trailing.start_pos()).saturating_sub(1));
                        let trail = SubstringRaw::mk(
                            trailing.str().clone(),
                            tstart,
                            trailing.stop_pos().clone(),
                        );
                        let stop = pos(pos_usize(end_pos).saturating_sub(1));
                        let mut v: Vec<char> = val.as_str().chars().collect();
                        v.pop();
                        let v: String = v.into_iter().collect();
                        let atom = Syntax::atom(
                            original(leading.clone(), start.clone(), trail, stop),
                            LString::new(&v),
                        );
                        return Syntax::node(
                            info.clone(),
                            kind.clone(),
                            LArray::from_vec(vec![atom]),
                        );
                    }
                }
            }
        }
        l.clone()
    };
    let n = lines.len();
    let mut new_lines = lines.clone();
    if n > 0 {
        new_lines[0] = drop_first(&new_lines[0]);
        new_lines[n - 1] = drop_last(&new_lines[n - 1]);
    }
    match lines.first().and_then(line_start) {
        None => mk_error(
            s,
            "internal error: expected code lines with original source info",
        ),
        Some(start) => {
            let s = pop_syntax(s);
            let base = state_stack_size(&s).saturating_sub(1);
            let (s, extended) = extend_trailing_above(&input_str(c), base, &pos(start + 1), s);
            if extended {
                let inner = Syntax::node(info2, null_kind(), LArray::from_vec(new_lines));
                push_syntax(
                    s,
                    Syntax::node(info, code_kind, LArray::from_vec(vec![inner])),
                )
            } else {
                mk_error(
                    s,
                    "internal error: expected a token below the inline code content",
                )
            }
        }
    }
}

/// `linebreakFn ctxt`.
pub fn linebreak_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    if ctxt.allow_newlines() {
        let ini_sz = state_stack_size(&s);
        let s = as_token_with(
            |c, s| {
                if line_continues(c, &s) {
                    skip_ch_fn('\n' as u32, c, s)
                } else {
                    mk_error(s, "newline")
                }
            },
            eat_spaces,
            c,
            s,
        );
        mk_node(s, doc_name(&["Inline", "linebreak"]), ini_sz)
    } else {
        b::error_fn(ls("Newlines not allowed here"), s)
    }
}

/// `notInLink ctxt`.
pub fn not_in_link(ctxt: &InlineCtxt, s: ParserState) -> ParserState {
    if ctxt.in_link() {
        // v4.35 and earlier: a plain error
        if slean_version::LEAN_MINOR < 36 {
            return mk_error(s, "Already in a link");
        }
        mk_unexpected_error(s, ls("a link inside a link"), List::nil(), true)
    } else {
        s
    }
}

/// `InlineCtxt.inner ctxt`: no trailing whitespace parser.
pub fn inline_ctxt_inner(ctxt: &InlineCtxt) -> InlineCtxt {
    slean_version::if_else_ge_4_36!({
        ctxt.clone()
            .with_tail(super::imports::doc_skip_fn_pap().into_obj())
    } else {
        ctxt.clone()
    })
}

fn tail_of(ctxt: &InlineCtxt) -> Closure {
    let _ = ctxt;
    slean_version::if_else_ge_4_36!({
        Closure::from_obj(ctxt.tail().clone())
    } else {
        super::imports::doc_skip_fn_pap()
    })
}

/// Which depth `emphLike` tracks.
#[derive(Clone, Copy)]
pub enum Emph {
    Emph,
    Bold,
}

impl Emph {
    fn get(self, ctxt: &InlineCtxt) -> Option<usize> {
        let d = match self {
            Emph::Emph => ctxt.emph_depth(),
            Emph::Bold => ctxt.bold_depth(),
        };
        d.get().map(|n| n.to_small().unwrap_or(usize::MAX))
    }
    fn set(self, ctxt: &InlineCtxt, v: usize) -> InlineCtxt {
        let v = lean_types::Option::some(Nat::small(v));
        match self {
            Emph::Emph => ctxt.clone().with_emph_depth(v),
            Emph::Bold => ctxt.clone().with_bold_depth(v),
        }
    }
}

/// `emphLike name delimKind char what plural noun getter setter ctxt` (for `emphFn`/`boldFn`).
#[allow(clippy::too_many_arguments)]
fn emph_like(
    name: Name,
    delim_kind: Name,
    ch: char,
    what: &str,
    plural: &str,
    noun: &str,
    which: Emph,
    ctxt: &InlineCtxt,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let outer_sz = state_stack_size(&s);
    let open_pos = state_pos(&s);
    let chu = ch as u32;
    // the opener: `atomicFn' (nodeFn delimKind <| asTokenFn (asTokenFn (opener ctxt) >> notFollowedByFn (…) "…"))`
    let depth = which.get(ctxt);
    let (what_s, plural_s, noun_s) = (what.to_owned(), plural.to_owned(), noun.to_owned());
    let dk = delim_kind.clone();
    let opener_tok = rs(move |c, s| {
        let sz = state_stack_size(&s);
        let (what_s, plural_s, noun_s) = (what_s.clone(), plural_s.clone(), noun_s.clone());
        let s = as_token_with(
            move |c, s| {
                let s = as_token_with(
                    move |c, s| match depth {
                        None => {
                            let msg = format!("{plural_s} to open {noun_s}");
                            let p = rs(move |c, s| expect_char(chu, &msg, c, s));
                            b::many1_fn(&p, c, s)
                        }
                        Some(0) | Some(1) => mk_unexpected_error(
                            s,
                            LString::new(&format!("no room left to {what_s} here")),
                            List::nil(),
                            true,
                        ),
                        Some(d) => {
                            let s =
                                expect_char(chu, &format!("'{ch}' to open nested {noun_s}"), c, s);
                            ok_then(s, |s| {
                                let one = rs(move |c, s| {
                                    b::satisfy_fn(
                                        CharPred::Lean(&rs_char_pred(move |x| x == chu)),
                                        &LString::new(&ch.to_string()),
                                        c,
                                        s,
                                    )
                                });
                                at_most_fn(
                                    &Nat::small(d - 2),
                                    &one,
                                    &LString::new(&format!("at most {} {}", d - 1, plural_s)),
                                    c,
                                    s,
                                )
                            })
                        }
                    },
                    skip_fn,
                    c,
                    s,
                );
                ok_then(s, |s| {
                    let sp = rs(|c, s| {
                        alternatives(
                            vec![
                                rs(|c, s| b::ch_fn(' ' as u32, false, c, s)),
                                rs(|c, s| b::ch_fn('\n' as u32, false, c, s)),
                            ],
                            c,
                            s,
                        )
                    });
                    b::not_followed_by_fn(&sp, &ls("space or newline after opener"), c, s)
                })
            },
            skip_fn,
            c,
            s,
        );
        mk_node(s, dk.clone(), sz)
    });
    let s = atomic_fn_prime(&opener_tok, c, s);
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let noun_s = noun.to_owned();
        let body = rs(move |c, s| {
            let open_stop = state_pos(&s);
            let count = open_stop - open_pos;
            let delimiter = input_extract(input(c), open_pos, open_stop);
            let inner = inline_ctxt_inner(&which.set(&ctxt, count));
            let p = rs(move |c, s| inline_fn(&inner, c, s));
            let s = b::many_fn(&p, c, s);
            let s = ok_then(s, |s| {
                unterminated_at_end(
                    &pos(open_pos),
                    &pos(open_stop),
                    &LString::new(&noun_s),
                    false,
                    c,
                    s,
                )
            });
            ok_then(s, |s| {
                let sz = state_stack_size(&s);
                let tail = tail_of(&ctxt);
                let msg = format!("'{}' to close {noun_s}", delimiter.as_str());
                let s = as_token_with(
                    move |c, s| {
                        let closer = rs(move |c, s| {
                            let s = no_space_before(chu, c, s);
                            ok_then(s, |s| {
                                let m = msg.clone();
                                let p = rs(move |c, s| expect_char(chu, &m, c, s));
                                rep_fn(&Nat::small(count), &p, c, s)
                            })
                        });
                        atomic_fn_prime(&closer, c, s)
                    },
                    |c, s| run(&tail, c, s),
                    c,
                    s,
                );
                mk_node(s, delim_kind.clone(), sz)
            })
        });
        recover_skip(&body, c, s)
    });
    mk_node(s, name, outer_sz)
}

fn expect_char(ch: u32, expected: &str, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if at_end(c, i) {
        mk_eoi_error(s, List::from_vec(vec![LString::new(expected)]))
    } else if get(c, i) == ch {
        next(s, input(c), i)
    } else {
        let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
        mk_unexpected_error(
            s,
            LString::new(&msg),
            List::from_vec(vec![LString::new(expected)]),
            true,
        )
    }
}

/// `emphLike.noSpaceBefore`.
fn no_space_before(ch: u32, c: &ParserContext, s: ParserState) -> ParserState {
    let p = state_pos(&s);
    if p == 0 {
        return s;
    }
    let prior = get(c, input_prev(input(c), p));
    if b::is_whitespace(prior) {
        let ch = char::from_u32(ch).unwrap_or('\u{fffd}');
        mk_unexpected_error(
            s,
            LString::new(&format!("unexpected space before the closing '{ch}'")),
            List::nil(),
            true,
        )
    } else {
        s
    }
}

/// `emphFn ctxt`.
pub fn emph_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    emph_like(
        doc_name(&["Inline", "emph"]),
        doc_name(&["emphDelimiter"]),
        '_',
        "emphasize",
        "underscores",
        "emphasis",
        Emph::Emph,
        ctxt,
        c,
        s,
    )
}

/// `boldFn ctxt`.
pub fn bold_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    emph_like(
        doc_name(&["Inline", "bold"]),
        doc_name(&["boldDelimiter"]),
        '*',
        "bold",
        "asterisks",
        "bold text",
        Emph::Bold,
        ctxt,
        c,
        s,
    )
}

/// `codeFn.codeContentsFn maxCount`.
fn code_contents_fn(max_count: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let ticks = rs(move |c, s| {
        as_token_with(
            move |c, s| {
                let s = b::satisfy_fn(
                    CharPred::Lean(&rs_char_pred(move |x| max_count > 0 && x == '`' as u32)),
                    &ls("unexpected character"),
                    c,
                    s,
                );
                ok_then(s, |s| {
                    let tick = rs(|c, s| b::ch_fn('`' as u32, false, c, s));
                    at_most_fn(
                        &Nat::small(max_count.saturating_sub(1)),
                        &tick,
                        &LString::new(&format!("at most {max_count} backticks")),
                        c,
                        s,
                    )
                })
            },
            skip_fn,
            c,
            s,
        )
    });
    let atomic_ticks = rs(move |c, s| atomic_fn_prime(&ticks, c, s));
    let other = rs(|c, s| {
        let i = state_pos(&s);
        let expected = "a character other than a backtick";
        if at_end(c, i) {
            mk_eoi_error(s, List::from_vec(vec![ls(expected)]))
        } else if get(c, i) != '`' as u32 && get(c, i) != '\n' as u32 {
            next(s, input(c), i)
        } else {
            let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
            mk_unexpected_error(
                s,
                LString::new(&msg),
                List::from_vec(vec![ls(expected)]),
                true,
            )
        }
    });
    b::orelse_fn(&atomic_ticks, &other, c, s)
}

/// `codeFn.codeLine maxCount`.
fn code_line(
    ctxt: &InlineCtxt,
    max_count: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let base_col = slean_version::if_else_ge_4_36!({
        ctxt.base_column().clone()
    } else {
        ctxt.min_indent().clone()
    });
    let body = rs(move |c, s| {
        let sz = state_stack_size(&s);
        let base_col = base_col.clone();
        let s = as_token_with(
            move |c, s| {
                let start = state_pos(&s);
                let s = b::many_fn(&rs(move |c, s| code_contents_fn(max_count, c, s)), c, s);
                if has_error(&s) {
                    return s;
                }
                let i = state_pos(&s);
                if at_end(c, i) {
                    if i == start {
                        code_contents_fn(max_count, c, s)
                    } else {
                        s
                    }
                } else if get(c, i) == '\n' as u32 {
                    next(s, input(c), i)
                } else if i == start {
                    code_contents_fn(max_count, c, s)
                } else {
                    s
                }
            },
            move |c, s| code_line_tail_ws(&base_col, c, s),
            c,
            s,
        );
        mk_node(s, super::doc_syntax::verso_code_line_kind().clone(), sz)
    });
    atomic_fn_prime(&body, c, s)
}

/// `codeFn.restOfLine rctx`.
fn code_rest_of_line(
    ini_sz: usize,
    ini_pos: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = restore(s, ini_sz, ini_pos);
    let sz0 = state_stack_size(&s);
    let s = {
        let sz1 = state_stack_size(&s);
        let s = {
            let sz2 = state_stack_size(&s);
            let s = as_token_with(
                |c, s| b::take_while_fn(CharPred::Rust(|ch| ch != '\n' as u32), c, s),
                skip_fn,
                c,
                s,
            );
            mk_node(s, super::doc_syntax::verso_code_line_kind().clone(), sz2)
        };
        mk_node(s, null_kind(), sz1)
    };
    let s = mk_node(s, super::doc_syntax::verso_code_kind().clone(), sz0);
    let s = ok_then(s, |s| code_boundary_spaces_to_ws(c, s));
    ok_then(s, |s| push_missing(c, s))
}

/// `codeFn ctxt`: inline code.
pub fn code_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let outer_sz = state_stack_size(&s);
    let open_pos = state_pos(&s);
    let opener = rs(|c, s| {
        let sz = state_stack_size(&s);
        let s = as_token_with(
            |c, s| {
                let p = rs(|c, s| expect_char('`' as u32, "backticks to open inline code", c, s));
                b::many1_fn(&p, c, s)
            },
            skip_fn,
            c,
            s,
        );
        mk_node(s, doc_name(&["codeDelimiter"]), sz)
    });
    let s = atomic_fn_prime(&opener, c, s);
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let rest = rs(move |c, s| {
            let open_stop = state_pos(&s);
            let count = open_stop - open_pos;
            let ctxt = ctxt.clone();
            let main = rs(move |c, s| {
                let or_unclosed = |s: ParserState, c: &ParserContext| {
                    if has_error(&s) {
                        let e = unclosed_code_error(c, &pos(open_pos), &pos(open_stop), count);
                        s.with_error_msg(lean_types::Option::some(e))
                    } else {
                        s
                    }
                };
                let sz = state_stack_size(&s);
                let ctxt2 = ctxt.clone();
                let s = b::many1_fn(
                    &rs(move |c, s| code_line(&ctxt2, count.saturating_sub(1), c, s)),
                    c,
                    s,
                );
                let s = mk_node(s, super::doc_syntax::verso_code_kind().clone(), sz);
                let s = or_unclosed(s, c);
                let s = ok_then(s, |s| code_boundary_spaces_to_ws(c, s));
                ok_then(s, |s| {
                    let sz = state_stack_size(&s);
                    let tail = tail_of(&ctxt);
                    let s = as_token_with(
                        move |c, s| {
                            let ticks = rs(move |c, s| {
                                let tick = rs(|c, s| {
                                    b::satisfy_fn(
                                        CharPred::Rust(|x| x == '`' as u32),
                                        &ls("backtick"),
                                        c,
                                        s,
                                    )
                                });
                                rep_fn(&Nat::small(count), &tick, c, s)
                            });
                            let s = atomic_fn_prime(&ticks, c, s);
                            let s = ok_then(s, |s| {
                                let more = rs(|c, s| {
                                    b::satisfy_fn(
                                        CharPred::Rust(|x| x == '`' as u32),
                                        &ls("`"),
                                        c,
                                        s,
                                    )
                                });
                                b::not_followed_by_fn(&more, &ls("backtick"), c, s)
                            });
                            or_unclosed(s, c)
                        },
                        |c, s| run(&tail, c, s),
                        c,
                        s,
                    );
                    mk_node(s, doc_name(&["codeDelimiter"]), sz)
                })
            });
            let rec = Closure::from_fn(3, move |args| {
                use lean_types::lean::parser::basic::{RecoveryContext, RecoveryContextApi};
                let rctx = RecoveryContext::from_obj(args[0].clone());
                let c = ParserContext::from_obj(args[1].clone());
                let s = ParserState::from_obj(args[2].clone());
                let (sz, p0) = (
                    rctx.initial_size().to_small().unwrap_or(0),
                    pos_usize(rctx.initial_pos()),
                );
                code_rest_of_line(sz, p0, &c, s).into_obj()
            });
            b::recover_fn(&main, &rec, c, s)
        });
        atomic_fn_prime(&rest, c, s)
    });
    mk_node(s, doc_name(&["Inline", "code"]), outer_sz)
}

/// `mathFn ctxt`: `$$…$$`-style display or `$…$` inline math.
pub fn math_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let mk = |kind: &'static str, marker: &'static str, delim: &'static str, ctxt: InlineCtxt| {
        rs(move |c, s| {
            let body = {
                let ctxt = ctxt.clone();
                rs(move |c, s| {
                    let sz = state_stack_size(&s);
                    let s = {
                        let sz2 = state_stack_size(&s);
                        let s = str_fn(&ls(delim), c, s);
                        mk_node(s, doc_name(&[marker]), sz2)
                    };
                    let s = ok_then(s, |s| code_fn(&ctxt, c, s));
                    mk_node(s, doc_name(&["Inline", kind]), sz)
                })
            };
            atomic_fn_prime(&body, c, s)
        })
    };
    alternatives(
        vec![
            mk("display_math", "displayMathMarker", "$$", ctxt.clone()),
            mk("inline_math", "inlineMathMarker", "$", ctxt.clone()),
        ],
        c,
        s,
    )
}

/// `textFn ctxt`: a run of text.
pub fn text_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let s = {
        let sz2 = state_stack_size(&s);
        let tail = tail_of(ctxt);
        let s = as_token_with(
            |c, s| b::many1_fn(&rs(inline_text_char_fn), c, s),
            |c, s| run(&tail, c, s),
            c,
            s,
        );
        mk_node(s, super::doc_syntax::verso_text_kind().clone(), sz2)
    };
    mk_node(s, doc_name(&["Inline", "text"]), sz)
}

/// `linkFn ctxt`.
pub fn link_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let c1 = ctxt.clone();
    let open = rs(move |c, s| {
        let s = not_in_link(&c1, s);
        let s = ok_then(s, |s| str_fn(&ls("["), c, s));
        ok_then(s, |s| {
            b::not_followed_by_fn(
                &rs(|c, s| b::ch_fn('^' as u32, false, c, s)),
                &ls("'^'"),
                c,
                s,
            )
        })
    });
    let s = atomic_fn_prime(&open, c, s);
    let s = ok_then(s, |s| {
        let c2 = ctxt.clone();
        let body = rs(move |c, s| {
            let inner = inline_ctxt_inner(&c2).with_in_link(true);
            let s = b::many1_fn(&rs(move |c, s| inline_fn(&inner, c, s)), c, s);
            let s = ok_then(s, |s| str_fn(&ls("]"), c, s));
            ok_then(s, |s| link_target_fn(&tail_of(&c2), c, s))
        });
        recover_eol(&body, c, s)
    });
    mk_node(s, doc_name(&["Inline", "link"]), sz)
}

/// `footnoteFn ctxt`.
pub fn footnote_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let c1 = ctxt.clone();
    let open = rs(move |c, s| {
        let s = not_in_link(&c1, s);
        ok_then(s, |s| str_fn(&ls("[^"), c, s))
    });
    let s = atomic_fn_prime(&open, c, s);
    let s = ok_then(s, |s| {
        let tail = tail_of(ctxt);
        let body = rs(move |c, s| {
            let sz2 = state_stack_size(&s);
            let s = as_token_with(
                |c, s| ref_name_fn(&ls("a footnote name"), c, s),
                skip_fn,
                c,
                s,
            );
            let s = mk_node(s, super::doc_syntax::verso_ref_kind().clone(), sz2);
            let s = ok_then(s, |s| close_ref_name(c, s));
            ok_then(s, |s| with_trailing(&tail, c, s))
        });
        recover_line_at_err_pos(&body, c, s)
    });
    mk_node(s, doc_name(&["Inline", "footnote"]), sz)
}

/// `linkTargetFn.notUrlEnd`.
fn not_url_end(c: &ParserContext, s: ParserState) -> ParserState {
    let ini = state_pos(&s);
    let s = satisfy_esc_fn(
        &rs_char_pred(|ch| ch != ')' as u32 && ch != '\n' as u32),
        &ls("unexpected character"),
        c,
        s,
    );
    let s = if has_error(&s) && state_pos(&s) == ini {
        set_error(s, error_expected(List::from_vec(vec![ls("URL")])))
    } else {
        s
    };
    ok_then(s, |s| {
        take_until_esc_fn(
            &rs_char_pred(|ch| ch == ')' as u32 || ch == '\n' as u32),
            c,
            s,
        )
    })
}

/// `linkTargetFn tail`: `[ref]` or `(url)`.
pub fn link_target_fn(tail: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let (t1, t2) = (tail.clone(), tail.clone());
    let reff = rs(move |c, s| {
        let sz = state_stack_size(&s);
        let s = atomic_fn_prime(&rs(|c, s| str_fn(&ls("["), c, s)), c, s);
        let t1 = t1.clone();
        let s = ok_then(s, |s| {
            let body = rs(move |c, s| {
                let sz2 = state_stack_size(&s);
                let s = as_token_with(
                    |c, s| ref_name_fn(&ls("a reference name"), c, s),
                    skip_fn,
                    c,
                    s,
                );
                let s = mk_node(s, super::doc_syntax::verso_ref_kind().clone(), sz2);
                let s = ok_then(s, |s| close_ref_name(c, s));
                ok_then(s, |s| with_trailing(&t1, c, s))
            });
            recover_eol_at_err_pos(&body, c, s)
        });
        mk_node(s, doc_name(&["LinkTarget", "ref"]), sz)
    });
    let url = rs(move |c, s| {
        let sz = state_stack_size(&s);
        let s = atomic_fn_prime(&rs(|c, s| str_fn(&ls("("), c, s)), c, s);
        let t2 = t2.clone();
        let s = ok_then(s, |s| {
            let body = rs(move |c, s| {
                let sz2 = state_stack_size(&s);
                let s = as_token_with(not_url_end, skip_fn, c, s);
                let s = mk_node(s, super::doc_syntax::verso_link_url_kind().clone(), sz2);
                let s = ok_then(s, |s| str_fn(&ls(")"), c, s));
                ok_then(s, |s| with_trailing(&t2, c, s))
            });
            recover_eol_at_err_pos(&body, c, s)
        });
        mk_node(s, doc_name(&["LinkTarget", "url"]), sz)
    });
    let s = alternatives(vec![reff, url], c, s);
    if has_error(&s) {
        match s.error_msg().get().cloned() {
            Some(e) => {
                use lean_types::lean::parser::types::ErrorApi;
                let e = e.with_expected(List::from_vec(vec![ls(
                    "link target '(url)' or '[ref]' (use '\\[' for a literal '[')",
                )]));
                set_error(s, e)
            }
            None => s,
        }
    } else {
        s
    }
}

/// `imageFn tail`.
pub fn image_fn(tail: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let s = atomic_fn_prime(&rs(|c, s| str_fn(&ls("!["), c, s)), c, s);
    let s = ok_then(s, |s| {
        let tail = tail.clone();
        let body = rs(move |c, s| {
            let sz2 = state_stack_size(&s);
            let s = as_token_with(
                |c, s| {
                    take_until_esc_fn(
                        &rs_char_pred(|ch| ch == ']' as u32 || ch == '\n' as u32),
                        c,
                        s,
                    )
                },
                skip_fn,
                c,
                s,
            );
            let s = mk_node(s, super::doc_syntax::verso_image_alt_kind().clone(), sz2);
            let s = ok_then(s, |s| str_fn(&ls("]"), c, s));
            ok_then(s, |s| link_target_fn(&tail, c, s))
        });
        recover_skip(&body, c, s)
    });
    mk_node(s, doc_name(&["Inline", "image"]), sz)
}

const ROLE_CLOSE_MSG: &str =
    "positional argument, named argument, flag, or '}' (use '\\{' for a literal '{')";

/// `roleFn.nameAndArgs base`.
fn role_name_and_args(base: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let s = with_trailing(&rs(eat_spaces), c, s);
    let s = ok_then(s, |s| {
        let closes = rs_char_pred(|ch| ch == '}' as u32);
        name_and_args_fn(&rs(arg_end_ws), &closes, c, s)
    });
    let s = ok_then(s, |s| ws_fallback(&rs(eat_spaces), base, c, s));
    ok_then(s, |s| {
        let start = state_pos(&s);
        let i = start;
        let s = if at_end(c, i) {
            mk_eoi_error(s, List::from_vec(vec![ls(ROLE_CLOSE_MSG)]))
        } else if get(c, i) == '}' as u32 {
            next(s, input(c), i)
        } else {
            let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
            mk_unexpected_error(
                set_pos(s, i),
                LString::new(&msg),
                List::from_vec(vec![ls(ROLE_CLOSE_MSG)]),
                true,
            )
        };
        ok_then(s, |s| b::raw_aux(start, false, c, s))
    })
}

fn null_node() -> Syntax {
    Syntax::node(SourceInfo::none(), null_kind(), LArray::new())
}

/// `roleFn ctxt`: `{name args}[content]`.
pub fn role_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let base = state_stack_size(&s);
    let s = atomic_fn_prime(&rs(|c, s| b::ch_fn('{' as u32, false, c, s)), c, s);
    let s = ok_then(s, |s| {
        // `nameAndArgsThenContent base`
        let closing_brace = rs(|c, s| {
            let body = rs(|c, s| {
                let s = ignore_with(
                    |c, s| {
                        b::take_until_fn(
                            CharPred::Rust(|ch| ch == '}' as u32 || ch == '\n' as u32),
                            c,
                            s,
                        )
                    },
                    c,
                    s,
                );
                ok_then(s, |s| b::ch_fn('}' as u32, false, c, s))
            });
            atomic_fn_prime(&body, c, s)
        });
        let s = recover_at_err_pos(
            &rs(move |c, s| role_name_and_args(base, c, s)),
            &closing_brace,
            c,
            s,
        );
        if has_error(&s) {
            let no_content = rs(|c, s| {
                let s = ignore_with(skip_to_newline, c, s);
                ok_then(s, |s| {
                    push_syntax(
                        push_syntax(push_syntax(s, null_node()), null_node()),
                        null_node(),
                    )
                })
            });
            recover_pending_error(&no_content, c, s)
        } else {
            let (c1, c2) = (ctxt.clone(), ctxt.clone());
            let bracketed = rs(move |c, s| {
                let open = rs(|c, s| {
                    let sz = state_stack_size(&s);
                    let s = expect_ch_fn('[' as u32, false, c, s);
                    mk_node(s, null_kind(), sz)
                });
                let s = atomic_fn_prime(&open, c, s);
                let c1 = c1.clone();
                ok_then(s, |s| {
                    let body = rs(move |c, s| {
                        let inner = inline_ctxt_inner(&c1);
                        let s = b::many_fn(&rs(move |c, s| inline_fn(&inner, c, s)), c, s);
                        ok_then(s, |s| {
                            let sz = state_stack_size(&s);
                            let s = expect_ch_fn(']' as u32, false, c, s);
                            let s = ok_then(s, |s| with_trailing(&tail_of(&c1), c, s));
                            mk_node(s, null_kind(), sz)
                        })
                    });
                    recover_eol_at_err_pos(&body, c, s)
                })
            });
            let non_bracketed = rs(move |c, s| {
                let body = {
                    let c2 = c2.clone();
                    rs(move |c, s| {
                        let s = push_syntax(s, null_node());
                        let sz = state_stack_size(&s);
                        let s = delimited_inline_fn(&c2, c, s);
                        let s = mk_node(s, null_kind(), sz);
                        push_syntax(s, null_node())
                    })
                };
                atomic_fn_prime(&body, c, s)
            });
            alternatives(vec![bracketed, non_bracketed], c, s)
        }
    });
    mk_node(s, doc_name(&["Inline", "role"]), sz)
}

fn expected_rs(
    msg: &'static str,
    p: impl Fn(&ParserContext, ParserState) -> ParserState + 'static,
) -> Closure {
    rs(move |c, s| {
        let ini = state_pos(&s);
        let s = p(c, s);
        if has_error(&s) && state_pos(&s) == ini {
            set_error(s, error_expected(List::from_vec(vec![ls(msg)])))
        } else {
            s
        }
    })
}

/// `delimitedInlineFn ctxt`.
pub fn delimited_inline_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let k = |ctxt: &InlineCtxt| ctxt.clone();
    let (a, b2, c3, d, e, f, g, h) = (
        k(ctxt),
        k(ctxt),
        k(ctxt),
        k(ctxt),
        k(ctxt),
        k(ctxt),
        k(ctxt),
        k(ctxt),
    );
    let alts = vec![
        expected_rs("'_'", move |c, s| emph_fn(&a, c, s)),
        expected_rs("'*'", move |c, s| bold_fn(&b2, c, s)),
        expected_rs("'`'", move |c, s| code_fn(&c3, c, s)),
        rs(move |c, s| math_fn(&d, c, s)),
        expected_rs("'{'", move |c, s| role_fn(&e, c, s)),
        rs(move |c, s| image_fn(&tail_of(&f), c, s)),
        rs(move |c, s| link_fn(&g, c, s)),
        rs(move |c, s| footnote_fn(&h, c, s)),
    ];
    alternatives(alts, c, s)
}

/// `inlineFn ctxt`: text, a line break or a delimited inline.
pub fn inline_fn(ctxt: &InlineCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let (a, b2, c3) = (ctxt.clone(), ctxt.clone(), ctxt.clone());
    let alts = vec![
        rs(move |c, s| text_fn(&a, c, s)),
        expected_rs("newline", move |c, s| linebreak_fn(&b2, c, s)),
        rs(move |c, s| delimited_inline_fn(&c3, c, s)),
    ];
    alternatives(alts, c, s)
}

/// `textLineFn ctxt recordTrailing`.
pub fn text_line_fn(
    ctxt: &InlineCtxt,
    record_trailing: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if !record_trailing {
        let ctxt = ctxt.clone();
        return b::many1_fn(&rs(move |c, s| inline_fn(&ctxt, c, s)), c, s);
    }
    let allow = ctxt.allow_newlines();
    let tail = rs(move |c, s| block_tail_ws(allow, c, s));
    let _ = &tail;
    let ctxt = slean_version::if_else_ge_4_36!({
        ctxt.clone().with_tail(tail.into_obj())
    } else {
        ctxt.clone()
    });
    let ini_sz = state_stack_size(&s);
    let mut s = s;
    let mut first = true;
    loop {
        let it_sz = state_stack_size(&s);
        let it_pos = state_pos(&s);
        let it_rec = s.recovered_errors().len();
        s = inline_fn(&ctxt, c, s);
        if has_error(&s) {
            if state_pos(&s) == it_pos && !first {
                s = restore(s, it_sz, it_pos);
            }
            break;
        }
        if state_pos(&s) == it_pos {
            s = mk_unexpected_error(
                s,
                ls("invalid 'many' parser combinator application, parser did not consume anything"),
                List::nil(),
                true,
            );
            break;
        }
        first = false;
        if s.recovered_errors().len() == it_rec {
            let p = state_pos(&s);
            if at_end(c, p) {
                break;
            } else if get(c, p) == '\n' as u32 {
                if allow {
                    let sz = state_stack_size(&s);
                    s = as_token_with(|c, s| skip_ch_fn('\n' as u32, c, s), eat_spaces, c, s);
                    s = mk_node(s, doc_name(&["Inline", "linebreak"]), sz);
                } else {
                    break;
                }
            } else if consumed_line_end(&s) {
                break;
            }
        } else if consumed_line_end(&s) {
            break;
        }
    }
    mk_node(s, null_kind(), ini_sz)
}

/// Entries for `codeFn`'s and `linkTargetFn`'s local definitions.
pub mod inline_parts {
    use super::*;
    /// `codeFn.codeContentsFn maxCount`.
    pub fn code_contents_fn(max_count: usize, c: &ParserContext, s: ParserState) -> ParserState {
        super::code_contents_fn(max_count, c, s)
    }
    /// `codeFn.codeLine ctxt maxCount`.
    pub fn code_line(
        ctxt: &InlineCtxt,
        max_count: usize,
        c: &ParserContext,
        s: ParserState,
    ) -> ParserState {
        super::code_line(ctxt, max_count, c, s)
    }
    /// `linkTargetFn.notUrlEnd`.
    pub fn not_url_end(c: &ParserContext, s: ParserState) -> ParserState {
        super::not_url_end(c, s)
    }
}

// ---------------------------------------------------------------------------------------------
// Part 6: block contexts and line-start checks (lines 1385-1520)

use lean_types::lean::data::position::{FileMap, FileMapApi, Position, PositionApi};
use lean_types::lean::doc_string::parser::{BlockCtxt, BlockCtxtApi};

fn nat_us(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

fn block_record_trailing(ctxt: &BlockCtxt) -> bool {
    let _ = ctxt;
    slean_version::if_else_ge_4_36!({ ctxt.record_trailing() } else { false })
}

/// `blockTrailingWs ctxt`.
pub fn block_trailing_ws(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    if block_record_trailing(ctxt) {
        line_tail_ws_fn(c, s)
    } else {
        s
    }
}

/// `blockSepFallback base`.
pub fn block_sep_fallback(base: usize, c: &ParserContext, s: ParserState) -> ParserState {
    if s.recovered_errors().len() == 0 {
        s
    } else {
        ws_fallback(&rs(line_tail_ws_fn), base, c, s)
    }
}

/// The smallest character boundary of `s` at or after byte `p` (`String.posGE`).
fn pos_ge(s: &str, p: usize) -> usize {
    let mut p = p.min(s.len());
    while !s.is_char_boundary(p) {
        p += 1;
    }
    p
}

/// `minContentIndent text startPos endPos init`: the least column of a non-empty line after the
/// first in the range.
pub fn min_content_indent(text: &FileMap, start: usize, end: usize, init: usize) -> usize {
    let src = text.source().clone();
    let src = src.as_str();
    let mut result = init;
    let mut this_line_col = 0usize;
    if end <= src.len() {
        let end = pos_ge(src, end);
        if start <= src.len() {
            let mut i = pos_ge(src, start);
            let mut after_newline = false;
            while i < src.len() {
                let ch = src[i..].chars().next().unwrap_or('\0');
                i += ch.len_utf8();
                if i > end {
                    break;
                }
                if ch == '\n' {
                    after_newline = true;
                    this_line_col = 0;
                } else if after_newline && ch != ' ' {
                    result = result.min(this_line_col);
                    after_newline = false;
                } else {
                    this_line_col += 1;
                }
            }
        }
    }
    result
}

fn to_position(text: &FileMap, p: usize) -> Position {
    crate::data::data::position::to_position(text.clone(), &pos(p))
}

/// `BlockCtxt.forDocString text openPos startPos endPos`.
pub fn block_ctxt_for_doc_string(
    text: &FileMap,
    open_pos: usize,
    start: usize,
    end: usize,
) -> BlockCtxt {
    let open_col = nat_us(to_position(text, open_pos).column());
    let close_col = nat_us(to_position(text, end).column());
    let base = min_content_indent(text, start, end, open_col.min(close_col));
    let position = to_position(text, start);
    let mk = |doc_start: Position| {
        slean_version::if_else_ge_4_36!({
            BlockCtxt::mk(
                true,
                false,
                lean_types::Option::none(),
                doc_start,
                Nat::small(base),
            )
        } else {
            BlockCtxt::mk(
                Nat::small(base),
                lean_types::Option::none(),
                lean_types::List::nil(),
                doc_start,
                Nat::small(base),
            )
        })
    };
    if nat_us(position.column()) <= base {
        mk(Position::mk(Nat::small(1), Nat::small(0)))
    } else {
        let src = text.source().clone();
        let src = src.as_str();
        let p = if start <= src.len() {
            let mut p = pos_ge(src, start);
            while p < src.len() && src.as_bytes()[p] == b' ' {
                p += 1;
            }
            p
        } else {
            src.len()
        };
        mk(to_position(text, p))
    }
}

/// `atDocStart ctxt c pos`.
pub fn at_doc_start(ctxt: &BlockCtxt, c: &ParserContext, p: usize) -> bool {
    let position = to_position(input(c).file_map(), p);
    let start = ctxt.doc_start_position();
    position.line() == start.line() && nat_us(position.column()) <= nat_us(start.column())
}

/// `atBolAt ctxt c pos`: only spaces before `pos` on its line, or the document's start.
pub fn at_bol_at(ctxt: &BlockCtxt, c: &ParserContext, p: usize) -> bool {
    let fm = input(c).file_map();
    let line = to_position(fm, p).line().clone();
    let line_start = pos_usize(&crate::data::data::position::line_start(fm, &line));
    let text = input_str(c);
    let only_spaces = text
        .as_str()
        .get(line_start.min(p)..p)
        .is_some_and(|t| t.chars().all(|ch| ch == ' '));
    only_spaces || at_doc_start(ctxt, c, p)
}

/// `atBol ctxt c s`.
pub fn at_bol(ctxt: &BlockCtxt, c: &ParserContext, s: &ParserState) -> bool {
    at_bol_at(ctxt, c, state_pos(s))
}

/// `atBaseColumn ctxt c pos`.
pub fn at_base_column(ctxt: &BlockCtxt, c: &ParserContext, p: usize) -> bool {
    nat_us(to_position(input(c).file_map(), p).column()) <= nat_us(ctxt.base_column())
        || at_doc_start(ctxt, c, p)
}

/// `bol ctxt`: fails unless at the beginning of a line.
pub fn bol(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    if at_bol(ctxt, c, &s) {
        s
    } else {
        let p = state_pos(&s);
        let position = to_position(input(c).file_map(), p);
        let msg = format!(
            "beginning of line at ⟨{}, {}⟩",
            position.line().to_small().unwrap_or(0),
            position.column().to_small().unwrap_or(0)
        );
        mk_error_at(s, &msg, p, None)
    }
}

/// `bolThen ctxt p description`.
pub fn bol_then(
    ctxt: &BlockCtxt,
    p: &Closure,
    description: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if at_bol(ctxt, c, &s) {
        let s = run(p, c, s);
        if has_error(&s) {
            let q = state_pos(&s);
            mk_error_at(s, description.as_str(), q, None)
        } else {
            s
        }
    } else {
        let q = state_pos(&s);
        mk_error_at(s, description.as_str(), q, None)
    }
}

// ---------------------------------------------------------------------------------------------
// Part 7: list-marker lookahead, dedent recovery, leading positions (lines 1585-1660)

/// `String.toNat?` of a run of ASCII digits.
fn digits_to_nat(digits: &str) -> Option<Nat> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let ten = Nat::small(10);
    Some(digits.bytes().fold(Nat::small(0), |acc, b| {
        slean_rt_std::nat::big_add(
            &slean_rt_std::nat::big_mul(&acc, &ten),
            &Nat::small((b - b'0') as usize),
        )
    }))
}

fn space_or_newline(c: &ParserContext, s: ParserState) -> ParserState {
    alternatives(
        vec![
            rs(|c, s| b::ch_fn(' ' as u32, false, c, s)),
            rs(|c, s| b::ch_fn('\n' as u32, false, c, s)),
        ],
        c,
        s,
    )
}

fn openers_then_indent(c: &ParserContext, s: ParserState) -> ParserState {
    let s = only_block_openers(c, s);
    ok_then(s, |s| check_indent_ge(&ls("list marker"), c, s))
}

/// `lookaheadOrderedListMarker p`: reads an ordered list marker ahead, then runs `p type n` from the
/// marker.
pub fn lookahead_ordered_list_marker(
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    use lean_types::lean::parser::types::{Error, ErrorApi};
    let ini_pos = state_pos(&s);
    let ini_sz = state_stack_size(&s);
    let s = openers_then_indent(c, s);
    if has_error(&s) {
        return shrink_stack(set_pos(s, ini_pos), ini_sz);
    }
    let num_pos = state_pos(&s);
    let s = ignore_with(
        |c, s| {
            b::take_while1_fn(
                CharPred::Rust(|ch| (0x30..=0x39).contains(&ch)),
                &ls("digits"),
                c,
                s,
            )
        },
        c,
        s,
    );
    if has_error(&s) {
        return shrink_stack(set_pos(s, ini_pos), ini_sz);
    }
    let digits = input_extract(input(c), num_pos, state_pos(&s));
    match digits_to_nat(digits.as_str()) {
        None => set_pos(
            mk_error(s, &format!("digits, got '{}'", digits.as_str())),
            ini_pos,
        ),
        Some(n) => {
            let i = state_pos(&s);
            if at_end(c, i) {
                return set_pos(mk_eoi_error(s, List::nil()), ini_pos);
            }
            let ch = get(c, i);
            let (s, has_next, ty) = if ch == '.' as u32 {
                (next(s, input(c), i), true, 0u8)
            } else if ch == ')' as u32 {
                (next(s, input(c), i), true, 1u8)
            } else {
                let other = char::from_u32(ch).unwrap_or('\u{fffd}');
                let e = Error::mk(
                    Syntax::missing(),
                    LString::new(&format!("unexpected '{other}'")),
                    List::from_vec(vec![ls("'.'"), ls("')'")]),
                );
                (set_error(s, e), false, 0u8)
            };
            if has_error(&s) {
                return set_pos(s, ini_pos);
            }
            let s = if has_next { space_or_newline(c, s) } else { s };
            if has_error(&s) {
                return set_pos(s, ini_pos);
            }
            let s = set_pos(shrink_stack(s, ini_sz), num_pos);
            let ty = lean_obj::Obj::boxed(ty as usize);
            let n = Int::of_nat(&n);
            ParserState::from_obj(p.apply(vec![
                ty,
                n.into_obj(),
                c.clone().into_obj(),
                s.into_obj(),
            ]))
        }
    }
}

/// `lookaheadUnorderedListMarker p`: reads an unordered list marker ahead, then runs `p type` from
/// the marker.
pub fn lookahead_unordered_list_marker(
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    use lean_types::lean::parser::types::{Error, ErrorApi};
    let ini_pos = state_pos(&s);
    let ini_sz = state_stack_size(&s);
    let s = openers_then_indent(c, s);
    let marker_pos = state_pos(&s);
    if has_error(&s) {
        return shrink_stack(set_pos(s, ini_pos), ini_sz);
    }
    let i = state_pos(&s);
    if at_end(c, i) {
        return shrink_stack(set_pos(mk_eoi_error(s, List::nil()), ini_pos), ini_sz);
    }
    let ch = get(c, i);
    let (s, ty) = match char::from_u32(ch).unwrap_or('\u{fffd}') {
        '*' => (next(s, input(c), i), 0u8),
        '-' => (next(s, input(c), i), 1u8),
        '+' => (next(s, input(c), i), 2u8),
        other => {
            let e = Error::mk(
                Syntax::missing(),
                LString::new(&format!("'{other}'")),
                List::from_vec(vec![ls("*"), ls("-"), ls("+")]),
            );
            (set_error(s, e), 2u8)
        }
    };
    if has_error(&s) {
        return set_pos(s, ini_pos);
    }
    let s = space_or_newline(c, s);
    if has_error(&s) {
        return set_pos(s, ini_pos);
    }
    let s = set_pos(shrink_stack(s, ini_sz), marker_pos);
    ParserState::from_obj(p.apply3(
        lean_obj::Obj::boxed(ty as usize),
        c.clone().into_obj(),
        s.into_obj(),
    ))
}

/// `skipUntilDedent indent`.
pub fn skip_until_dedent(indent: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    let s = skip_rest_of_line(c, s);
    ok_then(s, |s| {
        let indent = indent.clone();
        let line = rs(move |c, s| {
            let s = b::ch_fn(' ' as u32, false, c, s);
            let s = ok_then(s, |s| {
                b::take_while_fn(CharPred::Rust(|ch| ch == ' ' as u32), c, s)
            });
            let s = ok_then(s, |s| check_indent(&indent, c, s));
            ok_then(s, |s| skip_rest_of_line(c, s))
        });
        b::many_fn(&line, c, s)
    })
}

/// `recoverUnindent indent p finish`.
pub fn recover_unindent(
    indent: &Nat,
    p: &Closure,
    finish: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let (indent, finish) = (indent.clone(), finish.clone());
    let rec = rs(move |c, s| {
        let s = ignore_with(|c, s| skip_until_dedent(&indent, c, s), c, s);
        ok_then(s, |s| run(&finish, c, s))
    });
    recover_at_err_pos(p, &rec, c, s)
}

/// `setStartLeading startPos stx`: the leading whitespace of `stx`'s first token starts at
/// `startPos`.
pub fn set_start_leading(start: &PosRaw, stx: Syntax) -> Syntax {
    match slean_init::core_data::init::prelude::syntax_get_head_info_q(&stx)
        .get()
        .map(|i| i.view())
    {
        Some(SourceInfoView::Original {
            leading,
            pos: p,
            trailing,
            end_pos,
        }) => {
            let lead = SubstringRaw::mk(
                leading.str().clone(),
                start.clone(),
                leading.stop_pos().clone(),
            );
            let info = original(lead, p.clone(), trailing.clone(), end_pos.clone());
            slean_init::core_data::init::meta::defs::syntax_set_head_info(stx.clone(), info)
        }
        _ => stx,
    }
}

// ---------------------------------------------------------------------------------------------
// Part 8: the block parsers (lines 1540-2240)

slean_version::if_ge_4_36! {
    use lean_types::lean::doc_string::parser::{ListStyle, ListStyleView};
}
slean_version::if_lt_4_36! {
    #[derive(Clone, Copy)]
    pub enum ListStyle {
        Ordered(lean_types::lean::doc_string::parser::OrderedListType),
        Unordered(lean_types::lean::doc_string::parser::UnorderedListType),
    }
}

fn block_name(k: &str) -> Name {
    doc_name(&["Block", k])
}

/// `{ baseColumn := col }` and friends: a fresh inline context.
fn inline_ctxt(allow_newlines: bool, base_column: &Nat) -> InlineCtxt {
    slean_version::if_else_ge_4_36!({
        InlineCtxt::mk(
            allow_newlines,
            lean_types::Option::none(),
            lean_types::Option::none(),
            false,
            super::imports::doc_skip_fn_pap().into_obj(),
            base_column.clone(),
        )
    } else {
        InlineCtxt::mk(
            allow_newlines,
            base_column.clone(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            false,
        )
    })
}

fn not_top(ctxt: &BlockCtxt) -> BlockCtxt {
    slean_version::if_else_ge_4_36!({
        ctxt.clone().with_top_level(false)
    } else {
        ctxt.clone()
    })
}

/// `afterMarker marker ws contents`.
fn after_marker(
    marker: Closure,
    ws: Closure,
    contents: impl Fn(&ParserContext, ParserState) -> ParserState + 'static,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = atomic_fn_prime(&marker, c, s);
    ok_then(s, |s| {
        let body = rs(move |c, s| {
            let s = with_trailing(&ws, c, s);
            ok_then(s, |s| contents(c, s))
        });
        with_position_here(&body, c, s)
    })
}

fn lookahead_space_or_newline(c: &ParserContext, s: ParserState) -> ParserState {
    ignore_with(|c, s| b::lookahead_fn(&rs(space_or_newline), c, s), c, s)
}

/// `listItemFn ctxt style`.
pub fn list_item_fn(
    ctxt: &BlockCtxt,
    style: &ListStyle,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let sz = state_stack_size(&s);
    let style = style.clone();
    let marker = rs(move |c, s| {
        let s = check_indent_eq(&ls("list item marker"), c, s);
        let s = ok_then(s, |s| {
            let skip = rs(skip_fn);
            slean_version::if_else_ge_4_36!({
                match style.view() {
                    ListStyleView::Ordered { r#type } => {
                        ordered_list_marker(r#type as u8, &skip, c, s)
                    }
                    ListStyleView::Unordered { r#type } => {
                        unordered_list_marker(r#type as u8, &skip, c, s)
                    }
                }
            } else {
                match style {
                    ListStyle::Ordered(r#type) => ordered_list_marker(r#type as u8, &skip, c, s),
                    ListStyle::Unordered(r#type) => {
                        unordered_list_marker(r#type as u8, &skip, c, s)
                    }
                }
            })
        });
        ok_then(s, |s| lookahead_space_or_newline(c, s))
    });
    let ctxt = ctxt.clone();
    let s = after_marker(
        marker,
        rs(line_tail_ws_fn),
        move |c, s| blocks_fn(&ctxt, c, s),
        c,
        s,
    );
    mk_node(s, doc_name(&["ListItem", "item"]), sz)
}

/// `descItemFn ctxt`.
pub fn desc_item_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let base = state_stack_size(&s);
    let colon = rs(|c, s| {
        let s = check_indent_eq(&ls("description list item"), c, s);
        let s = ok_then(s, |s| {
            as_token_with(|c, s| b::ch_fn(':' as u32, false, c, s), skip_fn, c, s)
        });
        ok_then(s, |s| {
            ignore_with(
                |c, s| b::lookahead_fn(&rs(|c, s| b::ch_fn(' ' as u32, false, c, s)), c, s),
                c,
                s,
            )
        })
    });
    let ctxt = ctxt.clone();
    let s = after_marker(
        colon,
        rs(eat_spaces),
        move |c, s| {
            let s = text_line_fn(&inline_ctxt(true, ctxt.base_column()), true, c, s);
            let s = ok_then(s, |s| ws_fallback(&rs(line_tail_ws_fn), base, c, s));
            let s = ok_then(s, |s| {
                let ctxt = ctxt.clone();
                let body = rs(move |c, s| {
                    let s = check_indent_ge(&ls("description body"), c, s);
                    ok_then(s, |s| blocks1_fn(&ctxt, c, s))
                });
                recover_skip(&body, c, s)
            });
            ok_then(s, |s| ws_fallback(&rs(line_tail_ws_fn), base, c, s))
        },
        c,
        s,
    );
    mk_node(s, doc_name(&["DescItem", "item"]), sz)
}

/// `blockquoteFn ctxt`.
pub fn blockquote_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let base = state_stack_size(&s);
    let inner = not_top(ctxt);
    let s = after_marker(
        rs(|c, s| b::ch_fn('>' as u32, false, c, s)),
        rs(eat_spaces),
        move |c, s| blocks_fn(&inner, c, s),
        c,
        s,
    );
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let ws = rs(move |c, s| {
            let ctxt = ctxt.clone();
            let p = rs(move |c, s| {
                let s = eat_spaces(c, s);
                let ctxt = ctxt.clone();
                ok_then(s, |s| {
                    opt_nl_ws(&rs(move |c, s| block_trailing_ws(&ctxt, c, s)), c, s)
                })
            });
            unless_line_end_consumed(&p, c, s)
        });
        ws_fallback(&ws, base, c, s)
    });
    mk_node(s, block_name("blockquote"), sz)
}

fn list_items(ctxt: BlockCtxt, style: ListStyle) -> Closure {
    rs(move |c, s| {
        let (ctxt, style) = (ctxt.clone(), style.clone());
        let many = rs(move |c, s| {
            let (ctxt, style) = (ctxt.clone(), style.clone());
            b::many1_fn(&rs(move |c, s| list_item_fn(&ctxt, &style, c, s)), c, s)
        });
        with_position_here(&many, c, s)
    })
}

/// `unorderedListFn ctxt`.
pub fn unordered_list_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::doc_string::parser::UnorderedListType;
    let sz = state_stack_size(&s);
    let inner = not_top(ctxt);
    let p = Closure::from_fn_local(3, move |args| {
        let ty = args[0].unbox().unwrap_or(0) as u8;
        let ty = match ty {
            0 => UnorderedListType::Asterisk,
            1 => UnorderedListType::Dash,
            _ => UnorderedListType::Plus,
        };
        let c = ParserContext::from_obj(args[1].clone());
        let s = ParserState::from_obj(args[2].clone());
        let style = slean_version::if_else_ge_4_36!({
            {
                use lean_types::lean::doc_string::parser::ListStyleApi as _;
                ListStyle::unordered(ty)
            }
        } else {
            ListStyle::Unordered(ty)
        });
        run(&list_items(inner.clone(), style), &c, s).into_obj()
    });
    let s = lookahead_unordered_list_marker(&p, c, s);
    mk_node(s, block_name("ul"), sz)
}

/// `orderedListFn ctxt`.
pub fn ordered_list_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::doc_string::parser::OrderedListType;
    let sz = state_stack_size(&s);
    let inner = not_top(ctxt);
    let p = Closure::from_fn_local(4, move |args| {
        let ty = if args[0].unbox().unwrap_or(0) == 0 {
            OrderedListType::NumDot
        } else {
            OrderedListType::ParenAfter
        };
        let c = ParserContext::from_obj(args[2].clone());
        let s = ParserState::from_obj(args[3].clone());
        let style = slean_version::if_else_ge_4_36!({
            {
                use lean_types::lean::doc_string::parser::ListStyleApi as _;
                ListStyle::ordered(ty)
            }
        } else {
            ListStyle::Ordered(ty)
        });
        run(&list_items(inner.clone(), style), &c, s).into_obj()
    });
    let s = lookahead_ordered_list_marker(&p, c, s);
    mk_node(s, block_name("ol"), sz)
}

/// `definitionListFn ctxt`.
pub fn definition_list_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let start = rs(|c, s| {
        let s = only_block_openers(c, s);
        ok_then(s, |s| {
            ignore_with(
                |c, s| {
                    b::lookahead_fn(
                        &rs(|c, s| {
                            let s = b::ch_fn(':' as u32, false, c, s);
                            ok_then(s, |s| b::ch_fn(' ' as u32, false, c, s))
                        }),
                        c,
                        s,
                    )
                },
                c,
                s,
            )
        })
    });
    let s = atomic_fn_prime(&start, c, s);
    let s = ok_then(s, |s| {
        let inner = not_top(ctxt);
        let many = rs(move |c, s| {
            let inner = inner.clone();
            b::many1_fn(&rs(move |c, s| desc_item_fn(&inner, c, s)), c, s)
        });
        with_position_here(&many, c, s)
    });
    mk_node(s, block_name("dl"), sz)
}

/// `paraFn.blankInline stx`.
fn blank_inline(stx: &Syntax) -> bool {
    match slean_init::core_data::init::meta::defs::syntax_get_substring_q(stx, false, false).get() {
        Some(sub) => {
            let (b0, e0) = (pos_usize(sub.start_pos()), pos_usize(sub.stop_pos()));
            sub.str()
                .as_str()
                .get(b0..e0)
                .is_some_and(|t| t.chars().all(|ch| matches!(ch, ' ' | '\t' | '\r' | '\n')))
        }
        None => false,
    }
}

/// `paraFn ctxt`: a paragraph.
pub fn para_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let base = state_stack_size(&s);
    let start = state_pos(&s);
    let check_opener = at_block_start(c, &s);
    let sz = state_stack_size(&s);
    let s = if check_opener {
        b::not_followed_by_fn(&rs(block_opener_fn), &ls("block opener"), c, s)
    } else {
        s
    };
    let s = ok_then(s, |s| {
        text_line_fn(
            &inline_ctxt(true, ctxt.base_column()),
            block_record_trailing(ctxt),
            c,
            s,
        )
    });
    let s = ok_then(s, |s| {
        // `guardContent base startPos` (the stack read in place: a copy of it alive would make
        // `restore` copy the whole stack)
        let st = s.stx_stack();
        let content = (base..stack_size(st)).any(|i| {
            let element = stack_get(st, i);
            match element.view() {
                SyntaxView::Node { kind, args, .. } if *kind == null_kind() => {
                    args.iter().any(|x| !blank_inline(x))
                }
                _ => !blank_inline(&element),
            }
        });
        if content {
            return s;
        }
        mk_error(restore(s, base, start), "paragraph content")
    });
    mk_node(s, block_name("para"), sz)
}

/// `headerFn ctxt`: `# …` headers.
pub fn header_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::parser::types::Error;
    let sz = state_stack_size(&s);
    let base_col = nat_us(ctxt.base_column());
    let indent_msg = format!("'#' (header) to start at column {base_col}");
    // `inUnindentedBlock`
    let s = match cacheable_of(c).saved_pos_q().get() {
        None => s,
        Some(p) => {
            if nat_us(to_position(input(c).file_map(), pos_usize(p)).column()) <= base_col {
                s
            } else {
                let q = state_pos(&s);
                mk_error_at(s, &indent_msg, q, None)
            }
        }
    };
    let s = ok_then(s, |s| {
        let marker_pos = state_pos(&s);
        let s = bol(ctxt, c, s);
        let s = ok_then(s, |s| {
            let msz = state_stack_size(&s);
            let s = as_token_with(
                |c, s| b::many1_fn(&rs(|c, s| skip_ch_fn('#' as u32, c, s)), c, s),
                |c, s| {
                    let s = skip_ch_fn(' ' as u32, c, s);
                    ok_then(s, |s| {
                        b::take_while_fn(CharPred::Rust(|ch| ch == ' ' as u32), c, s)
                    })
                },
                c,
                s,
            );
            mk_node(s, doc_name(&["headerMarker"]), msz)
        });
        let s = ok_then(s, |s| {
            // `checkNonIndented markerPos`
            if at_base_column(ctxt, c, marker_pos) {
                s
            } else {
                let marker = stack_back(s.stx_stack());
                let arg0 =
                    slean_init::core_data::init::prelude::syntax_get_arg(&marker, &Nat::small(0));
                let e = Error::mk(
                    arg0,
                    ls(""),
                    List::from_vec(vec![LString::new(&indent_msg)]),
                );
                set_error(pop_syntax(s), e)
            }
        });
        let s = ok_then(s, |s| {
            b::lookahead_fn(
                &rs(|c, s| {
                    let i = state_pos(&s);
                    if at_end(c, i) {
                        mk_eoi_error(s, List::from_vec(vec![ls("header text")]))
                    } else if get(c, i) != '\n' as u32 {
                        next(s, input(c), i)
                    } else {
                        let msg = format!("unexpected {}", describe_char(get(c, i)).as_str());
                        mk_unexpected_error(
                            s,
                            LString::new(&msg),
                            List::from_vec(vec![ls("header text")]),
                            true,
                        )
                    }
                }),
                c,
                s,
            )
        });
        ok_then(s, |s| {
            text_line_fn(
                &inline_ctxt(false, ctxt.base_column()),
                block_record_trailing(ctxt),
                c,
                s,
            )
        })
    });
    mk_node(s, block_name("header"), sz)
}

fn spaces_rs(c: &ParserContext, s: ParserState) -> ParserState {
    b::take_while_fn(CharPred::Rust(|ch| ch == ' ' as u32), c, s)
}

/// `codeBlockFn ctxt`: fenced code blocks.
pub fn code_block_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let base = state_stack_size(&s);
    let col = current_column(c, &s);
    let ctxt = ctxt.clone();
    let body = rs(move |c, s| {
        let colv = Nat::small(col);
        let fence = {
            let colv = colv.clone();
            rs(move |c, s| {
                let fsz = state_stack_size(&s);
                let colv = colv.clone();
                let s = as_token_with(
                    |c, s| {
                        at_least_fn(
                            &Nat::small(3),
                            &rs(|c, s| skip_ch_fn('`' as u32, c, s)),
                            c,
                            s,
                        )
                    },
                    move |c, s| {
                        let s = spaces_rs(c, s);
                        let colv = colv.clone();
                        ok_then(s, |s| {
                            opt_nl_ws(&rs(move |c, s| eat_indent(&colv, c, s)), c, s)
                        })
                    },
                    c,
                    s,
                );
                mk_node(s, doc_name(&["codeBlockFence"]), fsz)
            })
        };
        let s = atomic_fn_prime(&fence, c, s);
        ok_then(s, |s| {
            // `withFence`
            let top = stack_back(s.stx_stack());
            let found = match top.view() {
                SyntaxView::Node { args, .. } if args.len() == 1 => {
                    match args.iter().next().map(|a| a.view()) {
                        Some(SyntaxView::Atom { info, val }) => match info.view() {
                            SourceInfoView::Original { pos: p, .. } => {
                                Some((pos_usize(p), val.clone()))
                            }
                            _ => None,
                        },
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some((open_pos, fence)) = found else {
                return mk_error(s, "internal error: expected a code block fence");
            };
            let width = fence.as_str().chars().count();
            let ctxt = ctxt.clone();
            let colv2 = colv.clone();
            let inner = rs(move |c, s| {
                let colv = colv2.clone();
                let s = {
                    let colv = colv.clone();
                    let opt = rs(move |c, s| {
                        let colv = colv.clone();
                        let tail = rs(move |c, s| {
                            let s = arg_end_ws(c, s);
                            let colv = colv.clone();
                            ok_then(s, |s| {
                                opt_nl_ws(&rs(move |c, s| eat_indent(&colv, c, s)), c, s)
                            })
                        });
                        name_and_args_fn(&tail, &rs_char_pred(|_| false), c, s)
                    });
                    b::optional_fn(&opt, c, s)
                };
                let s = ok_then(s, |s| {
                    let colv = colv.clone();
                    let p = rs(move |c, s| {
                        let colv = colv.clone();
                        let ws = rs(move |c, s| {
                            let s = ignore_with(
                                |c, s| {
                                    recover_eol_at_err_pos(
                                        &rs(|c, s| {
                                            newline_or_unexpected(
                                                &ls(
                                                    "positional argument, named argument, flag, or newline",
                                                ),
                                                c,
                                                s,
                                            )
                                        }),
                                        c,
                                        s,
                                    )
                                },
                                c,
                                s,
                            );
                            ok_then(s, |s| eat_indent(&colv, c, s))
                        });
                        ws_fallback(&ws, base, c, s)
                    });
                    unless_line_end_consumed(&p, c, s)
                });
                let s = ok_then(s, |s| {
                    let lsz = state_stack_size(&s);
                    let (colv_a, colv_b, ctxt2) = (colv.clone(), colv.clone(), ctxt.clone());
                    let blank = rs(move |c, s| {
                        let colv = colv_a.clone();
                        let line = rs(move |c, s| {
                            let ksz = state_stack_size(&s);
                            let colv = colv.clone();
                            let s = as_token_with(
                                |c, s| {
                                    let s = spaces_rs(c, s);
                                    ok_then(s, |s| nl(c, s))
                                },
                                move |c, s| eat_indent(&colv, c, s),
                                c,
                                s,
                            );
                            mk_node(s, super::doc_syntax::verso_code_line_kind().clone(), ksz)
                        });
                        atomic_fn_prime(&line, c, s)
                    });
                    let from = rs(move |c, s| code_from(&ctxt2, &colv_b, width, c, s));
                    let line = rs(move |c, s| b::orelse_fn(&blank, &from, c, s));
                    let s = b::many_fn(&line, c, s);
                    mk_node(s, super::doc_syntax::verso_code_block_kind().clone(), lsz)
                });
                let s = ok_then(s, |s| {
                    unterminated_delimiter_at_end(&pos(open_pos), &fence, &ls("code block"), c, s)
                });
                ok_then(s, |s| close_fence(&ctxt, open_pos, &fence, c, s))
            });
            let skip = rs(skip_fn);
            recover_unindent(&colv, &inner, &skip, c, s)
        })
    });
    let s = with_position_here(&body, c, s);
    mk_node(s, block_name("codeblock"), sz)
}

/// `codeBlockFn.codeFrom col width`.
fn code_from(
    ctxt: &BlockCtxt,
    col: &Nat,
    width: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ctxt = ctxt.clone();
    let head = rs(move |c, s| {
        let s = bol(&ctxt, c, s);
        ok_then(s, |s| {
            let look = rs(move |c, s| {
                ignore_with(
                    move |c, s| {
                        let s = spaces_rs(c, s);
                        let s = ok_then(s, |s| check_indent_ge(&ls("code block contents"), c, s));
                        ok_then(s, |s| {
                            let fence = rs(move |c, s| {
                                at_least_fn(
                                    &Nat::small(width),
                                    &rs(|c, s| skip_ch_fn('`' as u32, c, s)),
                                    c,
                                    s,
                                )
                            });
                            b::not_followed_by_fn(&fence, &ls("ending fence"), c, s)
                        })
                    },
                    c,
                    s,
                )
            });
            b::lookahead_fn(&look, c, s)
        })
    });
    let s = atomic_fn_prime(&head, c, s);
    ok_then(s, |s| {
        let ksz = state_stack_size(&s);
        let col = col.clone();
        let s = as_token_with(
            |c, s| {
                let s = b::many_fn(
                    &rs(|c, s| {
                        b::satisfy_fn(
                            CharPred::Rust(|ch| ch != '\n' as u32),
                            &ls("non-newline"),
                            c,
                            s,
                        )
                    }),
                    c,
                    s,
                );
                ok_then(s, |s| {
                    b::satisfy_fn(CharPred::Rust(|ch| ch == '\n' as u32), &ls("newline"), c, s)
                })
            },
            move |c, s| eat_indent(&col, c, s),
            c,
            s,
        );
        mk_node(s, super::doc_syntax::verso_code_line_kind().clone(), ksz)
    })
}

/// `codeBlockFn.closeFence openPos fence`.
fn close_fence(
    ctxt: &BlockCtxt,
    open_pos: usize,
    fence: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let line = to_position(input(c).file_map(), open_pos)
        .line()
        .to_small()
        .unwrap_or(0);
    let s = bol(ctxt, c, s);
    let s = ok_then(s, |s| spaces_rs(c, s));
    let s = ok_then(s, |s| {
        let msg = format!(
            "closing '{}' for the code block opened on line {line}",
            fence.as_str()
        );
        check_indent_eq(&LString::new(&msg), c, s)
    });
    let n = fence.as_str().chars().count();
    let s = ok_then(s, |s| {
        let tok = rs(move |c, s| {
            let fsz = state_stack_size(&s);
            let s = as_token_with(
                |c, s| {
                    rep_fn(
                        &Nat::small(n),
                        &rs(|c, s| skip_ch_fn('`' as u32, c, s)),
                        c,
                        s,
                    )
                },
                skip_fn,
                c,
                s,
            );
            mk_node(s, doc_name(&["codeBlockFence"]), fsz)
        });
        atomic_fn_prime(&tok, c, s)
    });
    let s = ok_then(s, |s| {
        b::not_followed_by_fn(
            &rs(|c, s| skip_ch_fn('`' as u32, c, s)),
            &ls("extra `"),
            c,
            s,
        )
    });
    ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let ws = rs(move |c, s| {
            let s = spaces_rs(c, s);
            let s = ok_then(s, |s| ignore_with(line_end, c, s));
            ok_then(s, |s| block_trailing_ws(&ctxt, c, s))
        });
        with_trailing(&ws, c, s)
    })
}

/// `directiveFn.delimiterAtom`.
fn delimiter_atom(stx: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } if args.len() == 1 => {
            args.iter().next().cloned().unwrap_or(stx.clone())
        }
        _ => stx,
    }
}

fn stx_to_string(stx: &Syntax) -> String {
    slean_init::core_data::init::data::format::basic::pretty(
        slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            stx.clone(),
            lean_types::Option::none(),
            false,
        ),
        slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
        Nat::small(0),
        Nat::small(0),
    )
    .as_str()
    .to_owned()
}

/// `directiveFn.withDelimiter atDepth p`.
fn with_delimiter(
    at_depth: usize,
    c: &ParserContext,
    s: ParserState,
    p: impl FnOnce(&SourceInfo, &LString, &ParserContext, ParserState) -> ParserState,
) -> ParserState {
    // the stack read in place: a copy of it alive while `p` runs would make `p`'s first push copy
    // the whole stack
    let n = stack_size(s.stx_stack());
    let get_back = |s: &ParserState, k: usize| -> Syntax {
        if n > k {
            stack_get(s.stx_stack(), n - 1 - k)
        } else {
            Syntax::missing()
        }
    };
    let idx = n.wrapping_sub(at_depth + 1);
    let elem = if idx < n {
        stack_get(s.stx_stack(), idx)
    } else {
        Syntax::missing()
    };
    let atom = delimiter_atom(elem);
    match atom.view() {
        SyntaxView::Atom { info, val } => {
            if val.as_str().chars().all(|ch| ch == ':') {
                p(info, val, c, s)
            } else {
                mk_error(
                    s,
                    &format!(
                        "Internal error - index {at_depth} wasn't the directive delimiter - it was the atom {}",
                        val.as_str()
                    ),
                )
            }
        }
        SyntaxView::Missing => push_syntax(s, Syntax::missing()),
        _ => {
            let msg = format!(
                "Internal error - index {at_depth} wasn't the directive delimiter - it was {} in {}, {}, {}, {}",
                stx_to_string(&atom),
                stx_to_string(&get_back(&s, 0)),
                stx_to_string(&get_back(&s, 1)),
                stx_to_string(&get_back(&s, 2)),
                stx_to_string(&get_back(&s, 3)),
            );
            mk_error(s, &msg)
        }
    }
}

fn info_pos(info: &SourceInfo) -> Option<usize> {
    match info.view() {
        SourceInfoView::Original { pos: p, .. } => Some(pos_usize(p)),
        SourceInfoView::Synthetic { pos: p, .. } => Some(pos_usize(p)),
        _ => None,
    }
}

/// `directiveFn ctxt`: `:::name args` … `:::`.
pub fn directive_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let base = state_stack_size(&s);
    let max = ctxt.max_directive().get().map(nat_us);
    let opener = rs(move |c, s| {
        let dsz = state_stack_size(&s);
        let s = as_token_with(
            |c, s| {
                at_least_fn(
                    &Nat::small(3),
                    &rs(|c, s| skip_ch_fn(':' as u32, c, s)),
                    c,
                    s,
                )
            },
            skip_fn,
            c,
            s,
        );
        let s = mk_node(s, doc_name(&["directiveDelimiter"]), dsz);
        // `guardOpenerSize`
        let s = ok_then(s, |s| {
            with_delimiter(0, c, s, |_, str, _c, s| {
                let x = str.as_str().len();
                match max {
                    Some(m) if x >= m => mk_error(s, "Too many ':'s here"),
                    _ => s,
                }
            })
        });
        let s = ok_then(s, |s| with_trailing(&rs(eat_spaces), c, s));
        ok_then(s, |s| {
            let stxs = LArray::from_vec(vec![
                Syntax::missing(),
                Syntax::node(SourceInfo::none(), null_kind(), LArray::new()),
            ]);
            let body = rs(move |c, s| {
                let tail = rs(|c, s| {
                    let s = arg_end_ws(c, s);
                    ok_then(s, |s| opt_nl_ws(&rs(line_tail_ws_fn), c, s))
                });
                let s = name_and_args_fn(&tail, &rs_char_pred(|_| false), c, s);
                ok_then(s, |s| {
                    let p = rs(move |c, s| {
                        let ws = rs(|c, s| {
                            ignore_with(
                                |c, s| {
                                    newline_or_unexpected(
                                        &ls(
                                            "positional argument, named argument, flag, or newline",
                                        ),
                                        c,
                                        s,
                                    )
                                },
                                c,
                                s,
                            )
                        });
                        ws_fallback(&ws, base, c, s)
                    });
                    unless_line_end_consumed(&p, c, s)
                })
            });
            recover_eol_with_at_err_pos(&stxs, &body, c, s)
        })
    });
    let s = atomic_fn_prime(&opener, c, s);
    let s = ok_then(s, |s| ws_fallback(&rs(line_tail_ws_fn), base, c, s));
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        with_delimiter(2, c, s, move |info, delimiter, c, s| match info_pos(info) {
            None => mk_error(
                s,
                "internal error: expected a positioned directive delimiter",
            ),
            Some(dpos) => {
                let delimiter = delimiter.clone();
                let inner = not_top(&ctxt).with_max_directive(lean_types::Option::some(
                    Nat::small(delimiter.as_str().len()),
                ));
                let ctxt2 = ctxt.clone();
                let body = rs(move |c, s| {
                    let s = blocks_fn(&inner, c, s);
                    ok_then(s, |s| {
                        let (delimiter, ctxt2) = (delimiter.clone(), ctxt2.clone());
                        let close = rs(move |c, s| {
                            let s = unterminated_delimiter_at_end(
                                &pos(dpos),
                                &delimiter,
                                &ls("directive"),
                                c,
                                s,
                            );
                            ok_then(s, |s| close_delimiter(&ctxt2, dpos, &delimiter, c, s))
                        });
                        recover_here_with(&LArray::from_vec(vec![Syntax::missing()]), &close, c, s)
                    })
                });
                with_position_at(&pos(dpos), &body, c, s)
            }
        })
    });
    mk_node(s, block_name("directive"), sz)
}

/// `directiveFn.closeDelimiter delimiterPos str`.
fn close_delimiter(
    ctxt: &BlockCtxt,
    dpos: usize,
    str: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let position = to_position(input(c).file_map(), dpos);
    let (line, col) = (
        position.line().to_small().unwrap_or(0),
        position.column().to_small().unwrap_or(0),
    );
    let description = format!(
        "closing '{}' for the directive opened on line {line} at column {col}",
        str.as_str()
    );
    let (str2, ctxt2) = (str.clone(), ctxt.clone());
    let p = rs(move |c, s| {
        let s = check_indent_eq(&str2, c, s);
        let s = ok_then(s, |s| {
            let dsz = state_stack_size(&s);
            let str3 = str2.clone();
            let s = as_token_with(move |c, s| str_fn(&str3, c, s), skip_fn, c, s);
            mk_node(s, doc_name(&["directiveDelimiter"]), dsz)
        });
        let s = ok_then(s, |s| {
            b::not_followed_by_fn(
                &rs(|c, s| b::ch_fn(':' as u32, false, c, s)),
                &ls("':'"),
                c,
                s,
            )
        });
        ok_then(s, |s| {
            let ctxt2 = ctxt2.clone();
            let ws = rs(move |c, s| {
                let s = eat_spaces(c, s);
                let s = ok_then(s, |s| ignore_with(line_end, c, s));
                ok_then(s, |s| block_trailing_ws(&ctxt2, c, s))
            });
            with_trailing(&ws, c, s)
        })
    });
    bol_then(ctxt, &p, &LString::new(&description), c, s)
}

/// `blockCommandFn ctxt`: `{name args}` on its own line.
pub fn block_command_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = state_pos(&s);
    let ini_sz = state_stack_size(&s);
    let ini_errs = s.recovered_errors().clone();
    // `intro`
    let s = atomic_fn_prime(&rs(|c, s| b::ch_fn('{' as u32, false, c, s)), c, s);
    let s = ok_then(s, |s| with_trailing(&rs(eat_spaces), c, s));
    let s = ok_then(s, |s| {
        name_and_args_fn(&rs(arg_end_ws), &rs_char_pred(|ch| ch == '}' as u32), c, s)
    });
    let s = ok_then(s, |s| name_arg_whitespace(c, s));
    let s = ok_then(s, |s| b::ch_fn('}' as u32, false, c, s));
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let ws = rs(move |c, s| {
            let s = eat_spaces(c, s);
            let s = ok_then(s, |s| ignore_with(line_end, c, s));
            ok_then(s, |s| block_trailing_ws(&ctxt, c, s))
        });
        with_trailing(&ws, c, s)
    });
    if has_error(&s) {
        // `restorePosOnErr`
        ParserState::mk(
            s.stx_stack().clone(),
            s.lhs_prec().clone(),
            pos(ini_pos),
            s.cache().clone(),
            s.error_msg().clone(),
            ini_errs,
        )
    } else {
        mk_node(s, block_name("command"), ini_sz)
    }
}

/// `linkRefFn.bracketedName`.
fn bracketed_name(c: &ParserContext, s: ParserState) -> ParserState {
    let ok = (|| {
        let mut i = state_pos(&s);
        if at_end(c, i) || get(c, i) != '[' as u32 {
            return false;
        }
        i = input_next(input(c), i);
        if at_end(c, i) || get(c, i) == '^' as u32 {
            return false;
        }
        loop {
            if at_end(c, i) {
                return false;
            }
            let ch = get(c, i);
            if ch == '\n' as u32 {
                return false;
            } else if ch == ']' as u32 {
                let j = input_next(input(c), i);
                return !at_end(c, j) && get(c, j) == ':' as u32;
            } else {
                i = input_next(input(c), i);
            }
        }
    })();
    if ok {
        s
    } else {
        let p = state_pos(&s);
        mk_error_at(s, "link reference definition", p, None)
    }
}

/// `linkRefFn.urlFn`: up to the line's end, without trailing spaces.
fn url_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let mut stop = state_pos(&s);
    let mut i = state_pos(&s);
    while !at_end(c, i) {
        let ch = get(c, i);
        if ch == '\n' as u32 {
            break;
        }
        i = input_next(input(c), i);
        if ch != ' ' as u32 {
            stop = i;
        }
    }
    set_pos(s, stop)
}

/// `linkRefFn c`: `[name]: url`.
pub fn link_ref_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::parser::types::Error;
    let sz = state_stack_size(&s);
    // `atLineStart`
    let s = if at_bol(ctxt, c, &s) {
        s
    } else if has_error(&bracketed_name(c, eat_spaces(c, s.clone()))) {
        let p = state_pos(&s);
        mk_error_at(s, "link reference definition", p, None)
    } else {
        let s2 = eat_spaces(c, s);
        let s2 = ok_then(s2, |s| b::ch_fn('[' as u32, false, c, s));
        let tk = stack_back(s2.stx_stack());
        set_error(
            s2,
            Error::mk(
                tk,
                ls("unexpected link reference definition (must be at start of line)"),
                List::nil(),
            ),
        )
    };
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let shape = rs(move |c, s| {
            ignore_with(
                |c, s| {
                    let s = bol(&ctxt, c, s);
                    ok_then(s, |s| bracketed_name(c, s))
                },
                c,
                s,
            )
        });
        atomic_fn_prime(&shape, c, s)
    });
    let s = ok_then(s, |s| b::ch_fn('[' as u32, false, c, s));
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let body = rs(move |c, s| {
            let rsz = state_stack_size(&s);
            let s = as_token_with(
                |c, s| ref_name_fn(&ls("a reference name"), c, s),
                skip_fn,
                c,
                s,
            );
            let s = mk_node(s, super::doc_syntax::verso_ref_kind().clone(), rsz);
            let s = ok_then(s, |s| close_ref_name_with(&ls("]:"), c, s));
            let s = ok_then(s, |s| with_trailing(&rs(eat_spaces), c, s));
            ok_then(s, |s| {
                let usz = state_stack_size(&s);
                let ctxt = ctxt.clone();
                let s = as_token_with(
                    url_fn,
                    move |c, s| {
                        let s = eat_spaces(c, s);
                        let s = ok_then(s, |s| ignore_with(line_end, c, s));
                        ok_then(s, |s| block_trailing_ws(&ctxt, c, s))
                    },
                    c,
                    s,
                );
                mk_node(s, super::doc_syntax::verso_link_ref_url_kind().clone(), usz)
            })
        });
        recover_line_at_err_pos(&body, c, s)
    });
    mk_node(s, block_name("link_ref"), sz)
}

/// `footnoteRefFn c`: `[^name]: text`.
pub fn footnote_ref_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = state_stack_size(&s);
    let ctxt2 = ctxt.clone();
    let head = rs(move |c, s| {
        let s = ignore_with(|c, s| bol(&ctxt2, c, s), c, s);
        let s = ok_then(s, |s| str_fn(&ls("[^"), c, s));
        let s = ok_then(s, |s| {
            let rsz = state_stack_size(&s);
            let s = as_token_with(
                |c, s| ref_name_fn(&ls("a footnote name"), c, s),
                skip_fn,
                c,
                s,
            );
            mk_node(s, super::doc_syntax::verso_ref_kind().clone(), rsz)
        });
        ok_then(s, |s| str_fn(&ls("]:"), c, s))
    });
    let s = atomic_fn_prime(&head, c, s);
    let s = ok_then(s, |s| with_trailing(&rs(eat_spaces), c, s));
    let s = ok_then(s, |s| {
        b::not_followed_by_fn(&rs(block_opener_fn), &ls("block opener"), c, s)
    });
    let s = ok_then(s, |s| check_indent_ge(&ls("footnote text"), c, s));
    let s = ok_then(s, |s| {
        text_line_fn(
            &inline_ctxt(true, ctxt.base_column()),
            block_record_trailing(ctxt),
            c,
            s,
        )
    });
    mk_node(s, block_name("footnote_ref"), sz)
}

/// `metadataBlockFn ctxt`: `%%%` … `%%%`.
pub fn metadata_block_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::parser::types::Error;
    let sz = state_stack_size(&s);
    // `atLineStart`
    let s = if at_bol(ctxt, c, &s) {
        s
    } else {
        let p = rs(|c, s| {
            let s = eat_spaces(c, s);
            ok_then(s, |s| str_fn(&ls("%%%"), c, s))
        });
        let s2 = atomic_fn_prime(&p, c, s);
        if has_error(&s2) {
            s2
        } else {
            let tk = stack_back(s2.stx_stack());
            set_error(
                s2,
                Error::mk(
                    tk,
                    ls("unexpected metadata block opener '%%%' (must be at start of line)"),
                    List::nil(),
                ),
            )
        }
    };
    // `opener`
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let p = rs(move |c, s| {
            let q = rs(|c, s| {
                let s = eat_spaces(c, s);
                ok_then(s, |s| str_fn(&ls("%%%"), c, s))
            });
            bol_then(&ctxt, &q, &ls("%%% (at line beginning)"), c, s)
        });
        atomic_fn_prime(&p, c, s)
    });
    let s = ok_then(s, |s| {
        let ws = rs(|c, s| {
            let s = eat_spaces(c, s);
            let s = ok_then(s, |s| {
                ignore_with(|c, s| b::ch_fn('\n' as u32, false, c, s), c, s)
            });
            ok_then(s, |s| eat_spaces(c, s))
        });
        with_trailing(&ws, c, s)
    });
    let s = ok_then(s, |s| {
        // `atBaseColumn`
        let base = nat_us(ctxt.base_column());
        if current_column(c, &s) == base {
            s
        } else {
            let p = state_pos(&s);
            mk_error_at(s, &format!("metadata contents at column {base}"), p, None)
        }
    });
    // `withPercents metadataContents.fn`
    let s = ok_then(s, |s| {
        let contents =
            b::pfn(crate::lean_globals::lean::doc_string::parser::METADATA_CONTENTS.get());
        let f = Closure::from_fn(1, |args| {
            use lean_types::lean::parser::types::ParserContextCore;
            let core = ParserContextCore::from_obj(args[0].clone());
            let tokens = lean_obj::retype(crate::data::data::trie::insert(
                lean_obj::retype(core.tokens().clone()),
                &ls("%%%"),
                lean_obj::Value::into_obj(ls("%%%")),
            ));
            core.with_tokens(tokens).into_obj()
        });
        adapt_uncacheable_context_fn(f, &contents, c, s)
    });
    // `closer`
    let s = ok_then(s, |s| {
        bol_then(
            ctxt,
            &rs(|c, s| str_fn(&ls("%%%"), c, s)),
            &ls("%%% (at line beginning)"),
            c,
            s,
        )
    });
    let s = ok_then(s, |s| {
        let ctxt = ctxt.clone();
        let ws = rs(move |c, s| {
            let s = eat_spaces(c, s);
            let s = ok_then(s, |s| {
                ignore_with(
                    |c, s| {
                        alternatives(
                            vec![rs(|c, s| b::ch_fn('\n' as u32, false, c, s)), rs(b::eoi_fn)],
                            c,
                            s,
                        )
                    },
                    c,
                    s,
                )
            });
            ok_then(s, |s| block_trailing_ws(&ctxt, c, s))
        });
        with_trailing(&ws, c, s)
    });
    mk_node(s, block_name("metadata_block"), sz)
}

/// `blockFn.skipBlank c s`.
fn skip_blank(c: &ParserContext, s: ParserState) -> ParserState {
    let mut s = s;
    let mut keep = state_pos(&s);
    loop {
        let i = state_pos(&s);
        if at_end(c, i) {
            break;
        }
        let ch = get(c, i);
        if ch == ' ' as u32 || ch == '\t' as u32 {
            s = next(s, input(c), i);
        } else if ch == '\n' as u32 {
            s = next(s, input(c), i);
            keep = state_pos(&s);
        } else {
            break;
        }
    }
    set_pos(s, keep)
}

/// `blockFn.noTabs`.
fn no_tabs(c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::parser::types::Error;
    let s1 = eat_spaces(c, s.clone());
    let p = state_pos(&s1);
    if at_end(c, p) {
        s
    } else if get(c, p) == '\t' as u32 {
        let err = Error::mk(
            Syntax::missing(),
            ls("tabs are not allowed; please configure your editor to expand them"),
            List::nil(),
        );
        let s2 = skip_blank(c, next(s1, input(c), p));
        let entry = Prod::new(pos(p), Prod::new(s2.stx_stack().clone(), err));
        let errs = s2.recovered_errors().clone().push(entry);
        s2.with_recovered_errors(errs)
    } else {
        s
    }
}

/// `blockFn c`: one block.
pub fn block_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let s = no_tabs(c, s);
    let s = ok_then(s, |s| check_indent_ge(&ls("block"), c, s));
    ok_then(s, |s| {
        let base = state_stack_size(&s);
        let k = || ctxt.clone();
        let (a, b2, c3, d, e, f, g, h, i, j, k2, l) =
            (k(), k(), k(), k(), k(), k(), k(), k(), k(), k(), k(), k());
        let openers = rs(move |c, s| {
            let alts = vec![
                rs({
                    let a = a.clone();
                    move |c, s| block_command_fn(&a, c, s)
                }),
                rs({
                    let b2 = b2.clone();
                    move |c, s| unordered_list_fn(&b2, c, s)
                }),
                rs({
                    let c3 = c3.clone();
                    move |c, s| ordered_list_fn(&c3, c, s)
                }),
                rs({
                    let d = d.clone();
                    move |c, s| definition_list_fn(&d, c, s)
                }),
                rs({
                    let e = e.clone();
                    move |c, s| header_fn(&e, c, s)
                }),
                rs({
                    let f = f.clone();
                    move |c, s| code_block_fn(&f, c, s)
                }),
                rs({
                    let g = g.clone();
                    move |c, s| directive_fn(&g, c, s)
                }),
                rs({
                    let h = h.clone();
                    move |c, s| blockquote_fn(&h, c, s)
                }),
                rs({
                    let i = i.clone();
                    move |c, s| link_ref_fn(&i, c, s)
                }),
                rs({
                    let j = j.clone();
                    move |c, s| footnote_ref_fn(&j, c, s)
                }),
                rs({
                    let k2 = k2.clone();
                    move |c, s| metadata_block_fn(&k2, c, s)
                }),
            ];
            let ini = state_pos(&s);
            let s = alternatives(alts, c, s);
            if has_error(&s) && state_pos(&s) == ini {
                set_error(
                    s,
                    error_expected(List::from_vec(vec![ls(
                        "block opener (at line start: '#', '>', ':', '*', '-', '+', '1.', '```', '%%%', '{…}')",
                    )])),
                )
            } else {
                s
            }
        });
        let para = rs(move |c, s| para_fn(&l, c, s));
        let s = b::orelse_fn(&openers, &para, c, s);
        if !block_record_trailing(ctxt) || has_error(&s) {
            s
        } else {
            block_sep_fallback(base, c, s)
        }
    })
}

fn record_trailing(ctxt: &BlockCtxt) -> BlockCtxt {
    slean_version::if_else_ge_4_36!({
        ctxt.clone().with_record_trailing(true)
    } else {
        ctxt.clone()
    })
}

/// `blocksFn c`: blocks, possibly none.
pub fn blocks_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let base = state_stack_size(&s);
    let inner = record_trailing(ctxt);
    b::sep_by_fn(
        true,
        &rs(move |c, s| block_fn(&inner, c, s)),
        &rs(move |c, s| block_sep_fallback(base, c, s)),
        c,
        s,
    )
}

/// `blocks1Fn c`: at least one block.
pub fn blocks1_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let base = state_stack_size(&s);
    let inner = record_trailing(ctxt);
    b::sep_by1_fn(
        true,
        &rs(move |c, s| block_fn(&inner, c, s)),
        &rs(move |c, s| block_sep_fallback(base, c, s)),
        c,
        s,
    )
}

/// `earlyStopErrorFn ctxt`: why the blocks stopped before the end of the input.
pub fn early_stop_error_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::parser::types::Error;
    let p = state_pos(&s);
    if at_end(c, p) {
        return s;
    }
    let fresh = set_pos(super::extension::mk_parser_state(&input_str(c)), p);
    let s2 = block_fn(ctxt, c, fresh);
    let (err_pos, e) = match s2.error_msg().get() {
        Some(e) => (state_pos(&s2), e.clone()),
        None => {
            let ch = char::from_u32(get(c, p)).unwrap_or('\u{fffd}');
            (
                p,
                Error::mk(
                    Syntax::missing(),
                    LString::new(&format!("unexpected '{ch}'")),
                    List::nil(),
                ),
            )
        }
    };
    if s.recovered_errors()
        .iter()
        .any(|x| pos_usize(x.fst()) == err_pos)
    {
        s
    } else {
        s.with_error_msg(lean_types::Option::some(e))
            .with_pos(pos(err_pos))
    }
}

/// `documentFn blockContext`: a whole document.
pub fn document_fn(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    let start = state_pos(&s);
    let base = state_stack_size(&s);
    let ctxt2 = ctxt.clone();
    let body = rs(move |c, s| {
        let s = ignore_with(line_tail_ws_fn, c, s);
        let s = ok_then(s, |s| blocks_fn(&ctxt2, c, s));
        let s = ok_then(s, |s| ws_fallback(&rs(doc_end_ws), base, c, s));
        ok_then(s, |s| early_stop_error_fn(&ctxt2, c, s))
    });
    let s = with_no_position(&body, c, s);
    if has_error(&s) {
        return s;
    }
    let s = mk_node(s, doc_name(&["document"]), base);
    let top = stack_back(s.stx_stack());
    push_syntax(pop_syntax(s), set_start_leading(&pos(start), top))
}

// ---------------------------------------------------------------------------------------------
// Part 9: the Verso switches (lines 2160-2300)

use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::parser::types::{Parser, ParserApi, ParserInfo};

/// `isGrowableVersoDelimiter ch`.
pub fn is_growable_verso_delimiter(ch: u32) -> bool {
    matches!(char::from_u32(ch), Some('*' | '_' | '`' | ':' | '#'))
}

fn options_bool(c: &ParserContext, path: &[&str]) -> Option<bool> {
    let name = path
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, ls(s)));
    let opts = c
        .to_parser_context_core()
        .to_parser_module_context()
        .options()
        .clone();
    crate::data::data::options::find_q(&opts, &name)
        .get()
        .map(|v| matches!(v.view(), DataValueView::OfBool { v: true }))
}

/// `ifVersoFn ifVerso ifNotVerso`: by the `doc.verso` option.
pub fn if_verso_fn(
    if_verso: &Closure,
    if_not: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if options_bool(c, &["doc", "verso"]).unwrap_or(false) {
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
    let use_verso = match options_bool(c, &["doc", "verso", "module"]) {
        Some(b) => b,
        None => options_bool(c, &["doc", "verso"]).unwrap_or(false),
    };
    if use_verso {
        run(if_verso, c, s)
    } else {
        run(if_not, c, s)
    }
}

/// `ifVerso ifVerso ifNotVerso`.
pub fn if_verso(a: &Parser, b2: &Parser) -> Parser {
    // v4.35 and earlier: the default (empty) info
    let info: ParserInfo = if slean_version::LEAN_MINOR < 36 {
        b::info_default()
    } else {
        b::orelse_info(a.info(), b2.info())
    };
    b::mk_parser(
        info,
        super::imports::if_verso_fn_pap(a.r#fn().clone(), b2.r#fn().clone()),
    )
}

/// `ifVersoModuleDocs ifVerso ifNotVerso`.
pub fn if_verso_module_docs(a: &Parser, b2: &Parser) -> Parser {
    // v4.35 and earlier: the default (empty) info
    let info: ParserInfo = if slean_version::LEAN_MINOR < 36 {
        b::info_default()
    } else {
        b::orelse_info(a.info(), b2.info())
    };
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

/// `locateError ictx pos e` (src/Lean/DocString/Parser.lean): where a Verso parse error is
/// reported. A token the error names gives the range (the parser's own `unexpected` text kept,
/// else one describing the token); else at the end or at a newline there is no range; else the
/// character at `pos`, or the whole run of a growable delimiter character.
pub fn locate_error(
    ictx: &lean_types::lean::parser::types::InputContext,
    p: lean_types::init::prelude::PosRaw,
    e: lean_types::lean::parser::types::Error,
) -> lean_types::Prod<
    lean_types::init::prelude::PosRaw,
    lean_types::Prod<
        lean_types::Option<lean_types::init::prelude::PosRaw>,
        lean_types::lean::parser::types::Error,
    >,
> {
    use lean_types::init::prelude::SyntaxView;
    use lean_types::lean::parser::types::ErrorApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    use lean_types::{Option as LOption, Prod, ProdApi as _};
    let tk = e.unexpected_tk().clone();
    if let Some(r) = crate::data::vocab::syntax::get_range_q(&tk, false).get() {
        let unexpected = if !e.unexpected().as_str().is_empty() {
            e.unexpected().clone()
        } else {
            LString::new(&match tk.view() {
                SyntaxView::Ident { .. } => "unexpected identifier".to_string(),
                SyntaxView::Atom { val, .. } => format!("unexpected token '{}'", val.as_str()),
                _ => "unexpected token".to_string(),
            })
        };
        return Prod::new(
            r.start().clone(),
            Prod::new(
                LOption::some(r.stop().clone()),
                e.with_unexpected(unexpected),
            ),
        );
    }
    let i = pos_usize(&p);
    if input_at_end(ictx, i) || input_get(ictx, i) == '\n' as u32 {
        return Prod::new(p, Prod::new(LOption::none(), e));
    }
    let ch = input_get(ictx, i);
    let stop = if is_growable_verso_delimiter(ch) {
        find_char_seq_end(ictx, ch, i)
    } else {
        input_next(ictx, i)
    };
    Prod::new(p, Prod::new(LOption::some(pos(stop)), e))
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
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
    {
        Err(e) if is_pp_backtrack(&e) => {
            m.state().set(s);
            lean_obj::closure::Closure::from_obj(f2)
                .call(m, Vec::new())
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
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
    {
        Err(e) if is_pp_backtrack(&e) => {
            m.state().set(s);
            lean_obj::closure::Closure::from_obj(p2)
                .call(m, Vec::new())
                .map_err(Exception::from_obj)
        }
        r => r,
    }
}

/// `ifVerso.formatter f1 f2` (src/Lean/DocString/Parser.lean): `f1 <|> f2`.
pub fn if_verso_formatter(
    m: &mut lean_types::monad::FormatterM<'_>,
    f1: Obj,
    f2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    formatter_or_else(m, f1, f2)
}

/// `ifVerso.parenthesizer p1 p2`: `p1 <|> p2`.
pub fn if_verso_parenthesizer(
    m: &mut lean_types::monad::ParenthesizerM<'_>,
    p1: Obj,
    p2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    parenthesizer_or_else(m, p1, p2)
}

/// `ifVersoModuleDocs.formatter f1 f2`: `f1 <|> f2`.
pub fn if_verso_module_docs_formatter(
    m: &mut lean_types::monad::FormatterM<'_>,
    f1: Obj,
    f2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    formatter_or_else(m, f1, f2)
}

/// `ifVersoModuleDocs.parenthesizer p1 p2`: `p1 <|> p2`.
pub fn if_verso_module_docs_parenthesizer(
    m: &mut lean_types::monad::ParenthesizerM<'_>,
    p1: Obj,
    p2: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    parenthesizer_or_else(m, p1, p2)
}

/// `withoutVersoSyntax._lam_0` (src/Lean/DocString/Parser.lean): `fun c => { c with options :=
/// c.options.set `doc.verso false }`, the context adaptation its closure carries.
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

/// `afterMarker marker ws contents c s`, exported: the parser functions compiled code passes.
pub fn after_marker_entry(
    marker: Obj,
    ws: Obj,
    contents: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let contents = Closure::from_obj(contents);
    after_marker(
        Closure::from_obj(marker),
        Closure::from_obj(ws),
        move |c, s| super::types::run(&contents, c, s),
        &c,
        s,
    )
}

/// `afterMarker`'s `_lam_0 contents c s`: `contents c s`.
pub fn after_marker_lam_0(contents: Obj, c: Obj, s: Obj) -> Obj {
    Closure::from_obj(contents).apply2(c, s)
}

/// `afterMarker`'s `_lam_1 p q c s`: `andthenFn p q c s`.
pub fn after_marker_lam_1(p: Obj, q: Obj, c: Obj, s: Obj) -> Obj {
    let (p, q) = (Closure::from_obj(p), Closure::from_obj(q));
    let c = ParserContext::from_obj(c);
    b::andthen_fn(&p, &q, &c, ParserState::from_obj(s)).into_obj()
}

/// `afterMarker`'s `_lam_2 ws k c s`: `withPositionHere (withTrailing ws >> k) c s`.
pub fn after_marker_lam_2(ws: Obj, k: Obj, c: Obj, s: Obj) -> Obj {
    let (ws, k) = (Closure::from_obj(ws), Closure::from_obj(k));
    let body = rs(move |c, s| {
        let s = with_trailing(&ws, c, s);
        ok_then(s, |s| super::types::run(&k, c, s))
    });
    let c = ParserContext::from_obj(c);
    with_position_here(&body, &c, ParserState::from_obj(s)).into_obj()
}
