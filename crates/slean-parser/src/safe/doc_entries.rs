//! Port entries of `Lean.DocString.Parser` (ports.pending.txt until their batch's landing gate),
//! with the signatures `cargo xtask abi-gen --exports` derives from compiled Lean. Part 1.

#![forbid(unsafe_code)]

use super::doc as d;
use super::types::{pos, pos_usize};
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::containers::{Boxed, Prod};
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::parser::types::{ParserContext, ParserState};
use lean_types::prelude::*;

fn cl(o: &Obj) -> Closure {
    Closure::from_obj(o.clone())
}

fn usize_of(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `skipFn`.
pub fn skip_fn(c: &ParserContext, s: &ParserState) -> ParserState {
    d::skip_fn(c, s.clone())
}
/// `isRefNameChar`.
pub fn is_ref_name_char(ch: char) -> bool {
    d::is_ref_name_char(ch as u32)
}
/// `ignoreFn`.
pub fn ignore_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::ignore_fn(&cl(&p), &c, s)
}
/// `lineTailWsFn`.
pub fn line_tail_ws_fn(c: &ParserContext, s: ParserState) -> ParserState {
    d::line_tail_ws_fn(c, s)
}
/// `asTokenFn`.
pub fn as_token_fn(p: Obj, trailing: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::as_token_fn(&cl(&p), &cl(&trailing), &c, s)
}
/// `atomicFn'`.
pub fn atomic_fn_prime(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::atomic_fn_prime(&cl(&p), &c, s)
}
/// `atLeastAux`.
pub fn at_least_aux(n: Nat, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::at_least_aux(&n, &cl(&p), &c, s)
}
/// `atLeastFn`.
pub fn at_least_fn(n: Nat, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::at_least_fn(&n, &cl(&p), &c, s)
}
/// `eatSpaces`.
pub fn eat_spaces(c: &ParserContext, s: ParserState) -> ParserState {
    d::eat_spaces(c, s)
}
/// `repFn`.
pub fn rep_fn(n: &Nat, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::rep_fn(n, &cl(&p), &c, s)
}
/// `describeChar`.
pub fn describe_char(ch: char) -> LString {
    d::describe_char(ch as u32)
}
/// `expectFn`.
pub fn expect_fn(p: Obj, expected: LString, c: &ParserContext, s: ParserState) -> ParserState {
    d::expect_fn(&cl(&p), &expected, c, s)
}
/// `expectChFn`.
pub fn expect_ch_fn(ch: char, trailing_ws: bool, c: ParserContext, s: ParserState) -> ParserState {
    d::expect_ch_fn(ch as u32, trailing_ws, &c, s)
}
/// `expectedFn`.
pub fn expected_fn(msg: LString, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::expected_fn(&msg, &cl(&p), &c, s)
}
/// `atMostAux`.
pub fn at_most_aux(n: Nat, p: Obj, msg: &LString, c: ParserContext, s: ParserState) -> ParserState {
    d::at_most_aux(&n, &cl(&p), msg, &c, s)
}
/// `atMostFn`.
pub fn at_most_fn(n: Nat, p: Obj, msg: &LString, c: ParserContext, s: ParserState) -> ParserState {
    d::at_most_fn(&n, &cl(&p), msg, &c, s)
}
/// `satisfyEscFn`.
pub fn satisfy_esc_fn(p: Obj, msg: LString, c: &ParserContext, s: ParserState) -> ParserState {
    d::satisfy_esc_fn(&cl(&p), &msg, c, s)
}
/// `takeUntilEscFn`.
pub fn take_until_esc_fn(p: Obj, c: &ParserContext, s: ParserState) -> ParserState {
    d::take_until_esc_fn(&cl(&p), c, s)
}
/// `extendLastTrailing`.
pub fn extend_last_trailing(
    input: LString,
    stop: PosRaw,
    stx: Syntax,
) -> Prod<Syntax, Boxed<bool>> {
    let (stx, b) = d::extend_last_trailing(&input, &stop, stx);
    Prod::new(stx, Boxed::new(b))
}
/// `extendTrailingAbove`.
pub fn extend_trailing_above(
    input: LString,
    base: &Nat,
    stop: PosRaw,
    s: ParserState,
) -> Prod<ParserState, Boxed<bool>> {
    let (s, b) = d::extend_trailing_above(&input, usize_of(base), &stop, s);
    Prod::new(s, Boxed::new(b))
}
/// `wsFallback`.
pub fn ws_fallback(ws: Obj, base: &Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::ws_fallback(&cl(&ws), usize_of(base), &c, s)
}
/// `withTrailing`.
pub fn with_trailing(ws: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_trailing(&cl(&ws), &c, s)
}
/// `eatIndent`.
pub fn eat_indent(col: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    d::eat_indent(col, c, s)
}
/// `afterLineEnd`.
pub fn after_line_end(c: &ParserContext, s: &ParserState) -> bool {
    d::after_line_end(c, s)
}
/// `codeLineTailWs`.
pub fn code_line_tail_ws(col: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    d::code_line_tail_ws(col, c, s)
}
/// `consumedLineEnd`.
pub fn consumed_line_end(s: &ParserState) -> bool {
    d::consumed_line_end(s)
}
/// `atNewLine`.
pub fn at_new_line(c: &ParserContext, s: &ParserState) -> bool {
    d::at_new_line(c, s)
}
/// `unlessLineEndConsumed`.
pub fn unless_line_end_consumed(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::unless_line_end_consumed(&cl(&p), &c, s)
}
/// `optNlWs`.
pub fn opt_nl_ws(blanks: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::opt_nl_ws(&cl(&blanks), &c, s)
}
/// `docEndWs`.
pub fn doc_end_ws(c: ParserContext, s: ParserState) -> ParserState {
    d::doc_end_ws(&c, s)
}
/// `asTokenAux`.
pub fn as_token_aux(trailing: Obj, start: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    d::as_token_aux(&cl(&trailing), pos_usize(&start), &c, s)
}
/// `withCurrentColumn`.
pub fn with_current_column(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_current_column(&cl(&p), &c, s)
}
/// `withPositionAt`.
pub fn with_position_at(at: PosRaw, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_position_at(&at, &cl(&p), &c, s)
}
/// `withPositionHere`.
pub fn with_position_here(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_position_here(&cl(&p), &c, s)
}
/// `withNoPosition`.
pub fn with_no_position(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_no_position(&cl(&p), &c, s)
}
/// `checkIndent`.
pub fn check_indent(col: Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::check_indent(&col, &c, s)
}
/// `checkIndentGe`.
pub fn check_indent_ge(what: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::check_indent_ge(&what, &c, s)
}
/// `checkIndentEq`.
pub fn check_indent_eq(what: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::check_indent_eq(&what, &c, s)
}
/// `withStartPos`.
pub fn with_start_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_start_pos(&cl(&p), &c, s)
}
/// `atomAt`.
pub fn atom_at(c: ParserContext, start: PosRaw, stop: PosRaw) -> Syntax {
    d::atom_at(&c, &start, &stop)
}
/// `ParserContext.currentColumn`.
pub fn current_column(c: ParserContext, s: &ParserState) -> Nat {
    let _ = pos(0);
    Nat::small(d::current_column(&c, s))
}
