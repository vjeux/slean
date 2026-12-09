//! Port of Lean v4.36.0's `src/Lean/DocString/Parser.lean` (Verso docstring parser; Copyright
//! Lean FRO, LLC, Apache 2.0) on lean-obj's safe API: the parser functions over `ParserContext`
//! and `ParserState`, as the rest of slean-parser's safe port. Part 1: the combinators and
//! whitespace helpers (`atomicFn'` … `atomAt`).

#![forbid(unsafe_code)]

use super::basic::{self as b, CharPred};
use super::types::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::containers::List;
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
