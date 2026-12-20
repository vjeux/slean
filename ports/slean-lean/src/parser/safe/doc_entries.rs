//! Port entries of `Lean.DocString.Parser` (`# pending` in ports.txt until their batch's landing gate),
//! with the signatures abi-verify checks against compiled Lean's IR. Part 1.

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
#[lean_obj::lean_export("Lean.Doc.Parser.skipFn", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn skip_fn(c: &ParserContext, s: &ParserState) -> ParserState {
    d::skip_fn(c, s.clone())
}
/// `isRefNameChar`.
#[lean_obj::lean_export("Lean.Doc.Parser.isRefNameChar", boxed)]
pub fn is_ref_name_char(ch: char) -> bool {
    d::is_ref_name_char(ch as u32)
}
/// `ignoreFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.ignoreFn")]
pub fn ignore_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::ignore_fn(&cl(&p), &c, s)
}
/// `lineTailWsFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.lineTailWsFn", boxed)]
pub fn line_tail_ws_fn(c: &ParserContext, s: ParserState) -> ParserState {
    d::line_tail_ws_fn(c, s)
}
/// `asTokenFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.asTokenFn")]
pub fn as_token_fn(p: Obj, trailing: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::as_token_fn(&cl(&p), &cl(&trailing), &c, s)
}
/// `atomicFn'`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atomicFn'")]
pub fn atomic_fn_prime(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::atomic_fn_prime(&cl(&p), &c, s)
}
/// `atLeastAux`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atLeastAux")]
pub fn at_least_aux(n: Nat, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::at_least_aux(&n, &cl(&p), &c, s)
}
/// `atLeastFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atLeastFn")]
pub fn at_least_fn(n: Nat, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::at_least_fn(&n, &cl(&p), &c, s)
}
/// `eatSpaces`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.eatSpaces", boxed)]
pub fn eat_spaces(c: &ParserContext, s: ParserState) -> ParserState {
    d::eat_spaces(c, s)
}
/// `repFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.repFn", boxed)]
pub fn rep_fn(n: &Nat, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::rep_fn(n, &cl(&p), &c, s)
}
/// `describeChar`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.describeChar", boxed)]
pub fn describe_char(ch: char) -> LString {
    d::describe_char(ch as u32)
}
/// `expectFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.expectFn", boxed)]
pub fn expect_fn(p: Obj, expected: LString, c: &ParserContext, s: ParserState) -> ParserState {
    d::expect_fn(&cl(&p), &expected, c, s)
}
/// `expectChFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.expectChFn", boxed)]
pub fn expect_ch_fn(ch: char, trailing_ws: bool, c: ParserContext, s: ParserState) -> ParserState {
    d::expect_ch_fn(ch as u32, trailing_ws, &c, s)
}
/// `expectedFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.expectedFn")]
pub fn expected_fn(msg: LString, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::expected_fn(&msg, &cl(&p), &c, s)
}
/// `atMostAux`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atMostAux", boxed)]
pub fn at_most_aux(n: Nat, p: Obj, msg: &LString, c: ParserContext, s: ParserState) -> ParserState {
    d::at_most_aux(&n, &cl(&p), msg, &c, s)
}
/// `atMostFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atMostFn", boxed)]
pub fn at_most_fn(n: Nat, p: Obj, msg: &LString, c: ParserContext, s: ParserState) -> ParserState {
    d::at_most_fn(&n, &cl(&p), msg, &c, s)
}
/// `satisfyEscFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.satisfyEscFn", boxed)]
pub fn satisfy_esc_fn(p: Obj, msg: LString, c: &ParserContext, s: ParserState) -> ParserState {
    d::satisfy_esc_fn(&cl(&p), &msg, c, s)
}
/// `takeUntilEscFn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.takeUntilEscFn",
    boxed
)]
pub fn take_until_esc_fn(p: Obj, c: &ParserContext, s: ParserState) -> ParserState {
    d::take_until_esc_fn(&cl(&p), c, s)
}
/// `extendLastTrailing`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.extendLastTrailing")]
pub fn extend_last_trailing(
    input: LString,
    stop: PosRaw,
    stx: Syntax,
) -> Prod<Syntax, Boxed<bool>> {
    let (stx, b) = d::extend_last_trailing(&input, &stop, stx);
    Prod::new(stx, Boxed::new(b))
}
/// `extendTrailingAbove`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.extendTrailingAbove",
    boxed
)]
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
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.wsFallback", boxed)]
pub fn ws_fallback(ws: Obj, base: &Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::ws_fallback(&cl(&ws), usize_of(base), &c, s)
}
/// `withTrailing`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withTrailing")]
pub fn with_trailing(ws: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_trailing(&cl(&ws), &c, s)
}
/// `eatIndent`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.eatIndent", boxed)]
pub fn eat_indent(col: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    d::eat_indent(col, c, s)
}
/// `afterLineEnd`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.afterLineEnd", boxed)]
pub fn after_line_end(c: &ParserContext, s: &ParserState) -> bool {
    d::after_line_end(c, s)
}
/// `codeLineTailWs`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.codeLineTailWs",
    boxed
)]
pub fn code_line_tail_ws(col: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    d::code_line_tail_ws(col, c, s)
}
/// `consumedLineEnd`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.consumedLineEnd",
    boxed
)]
pub fn consumed_line_end(s: &ParserState) -> bool {
    d::consumed_line_end(s)
}
/// `atNewLine`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atNewLine", boxed)]
pub fn at_new_line(c: &ParserContext, s: &ParserState) -> bool {
    d::at_new_line(c, s)
}
/// `unlessLineEndConsumed`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.unlessLineEndConsumed")]
pub fn unless_line_end_consumed(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::unless_line_end_consumed(&cl(&p), &c, s)
}
/// `optNlWs`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.optNlWs")]
pub fn opt_nl_ws(blanks: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::opt_nl_ws(&cl(&blanks), &c, s)
}
/// `docEndWs`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.docEndWs")]
pub fn doc_end_ws(c: ParserContext, s: ParserState) -> ParserState {
    d::doc_end_ws(&c, s)
}
/// `asTokenAux`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.asTokenAux")]
pub fn as_token_aux(trailing: Obj, start: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    d::as_token_aux(&cl(&trailing), pos_usize(&start), &c, s)
}
/// `withCurrentColumn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withCurrentColumn")]
pub fn with_current_column(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_current_column(&cl(&p), &c, s)
}
/// `withPositionAt`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withPositionAt")]
pub fn with_position_at(at: PosRaw, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_position_at(&at, &cl(&p), &c, s)
}
/// `withPositionHere`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withPositionHere")]
pub fn with_position_here(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_position_here(&cl(&p), &c, s)
}
/// `withNoPosition`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withNoPosition")]
pub fn with_no_position(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_no_position(&cl(&p), &c, s)
}
/// `checkIndent`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.checkIndent", boxed)]
pub fn check_indent(col: &Nat, c: ParserContext, s: ParserState) -> ParserState {
    let col = col.clone();
    d::check_indent(&col, &c, s)
}
/// `checkIndentGe`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.checkIndentGe")]
pub fn check_indent_ge(what: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::check_indent_ge(&what, &c, s)
}
/// `checkIndentEq`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.checkIndentEq")]
pub fn check_indent_eq(what: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::check_indent_eq(&what, &c, s)
}
/// `withStartPos`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withStartPos")]
pub fn with_start_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_start_pos(&cl(&p), &c, s)
}
/// `atomAt`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atomAt")]
pub fn atom_at(c: ParserContext, start: PosRaw, stop: PosRaw) -> Syntax {
    d::atom_at(&c, &start, &stop)
}
/// `ParserContext.currentColumn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Parser.ParserContext.currentColumn",
    boxed
)]
pub fn current_column(c: ParserContext, s: &ParserState) -> Nat {
    let _ = pos(0);
    Nat::small(d::current_column(&c, s))
}

// Part 2.

use lean_types::lean::doc_string::parser::{OrderedListType, UnorderedListType};
use lean_types::lean::parser::types::{Error, InputContext};

/// `unterminatedError`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.unterminatedError",
    boxed
)]
pub fn unterminated_error(
    c: ParserContext,
    open_pos: PosRaw,
    open_stop: PosRaw,
    what: LString,
    name_line: bool,
) -> Error {
    d::unterminated_error(&c, &open_pos, &open_stop, &what, name_line)
}
/// `unterminatedAtEnd`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.unterminatedAtEnd",
    boxed
)]
pub fn unterminated_at_end(
    open_pos: PosRaw,
    open_stop: PosRaw,
    what: LString,
    name_line: bool,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::unterminated_at_end(&open_pos, &open_stop, &what, name_line, &c, s)
}
/// `findCharSeqEnd`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.findCharSeqEnd",
    boxed
)]
pub fn find_char_seq_end(ictx: &InputContext, ch: char, p: PosRaw) -> PosRaw {
    pos(d::find_char_seq_end(ictx, ch as u32, pos_usize(&p)))
}
/// `longerBackticks?`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.longerBackticks?",
    boxed
)]
pub fn longer_backticks(
    c: &ParserContext,
    count: &Nat,
    start: PosRaw,
) -> lean_types::Option<Prod<PosRaw, PosRaw>> {
    lean_types::Option::from_option(
        d::longer_backticks(c, usize_of(count), pos_usize(&start))
            .map(|(a, z)| Prod::new(pos(a), pos(z))),
    )
}
/// `unclosedCodeError`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.unclosedCodeError",
    boxed
)]
pub fn unclosed_code_error(
    c: ParserContext,
    open_pos: PosRaw,
    open_stop: PosRaw,
    count: &Nat,
) -> Error {
    let count = count.clone();
    d::unclosed_code_error(&c, &open_pos, &open_stop, usize_of(&count))
}
/// `unterminatedDelimiterAtEnd`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.unterminatedDelimiterAtEnd",
    boxed
)]
pub fn unterminated_delimiter_at_end(
    open_pos: PosRaw,
    delimiter: &LString,
    what: LString,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::unterminated_delimiter_at_end(&open_pos, delimiter, &what, &c, s)
}
/// `atBlockStart`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBlockStart", boxed)]
pub fn at_block_start(c: ParserContext, s: &ParserState) -> bool {
    d::at_block_start(&c, s)
}
/// `onlyBlockOpeners`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.onlyBlockOpeners")]
pub fn only_block_openers(c: ParserContext, s: ParserState) -> ParserState {
    d::only_block_openers(&c, s)
}
/// `nl`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.nl", boxed)]
pub fn nl(c: &ParserContext, s: ParserState) -> ParserState {
    d::nl(c, s)
}
/// `lineEnd`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.lineEnd", boxed)]
pub fn line_end(c: &ParserContext, s: ParserState) -> ParserState {
    d::line_end(c, s)
}
/// `pushMissing`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.pushMissing",
    boxed,
    red_arg(x1)
)]
pub fn push_missing(c: &ParserContext, s: ParserState) -> ParserState {
    d::push_missing(c, s)
}
/// `strFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.strFn")]
pub fn str_fn(str: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::str_fn(&str, &c, s)
}
/// `unorderedListMarker`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.unorderedListMarker", boxed, repr(x0 = u8))]
pub fn unordered_list_marker(
    ty: UnorderedListType,
    trailing: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::unordered_list_marker(ty as u8, &cl(&trailing), &c, s)
}
/// `orderedListMarker`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.orderedListMarker", boxed, repr(x0 = u8))]
pub fn ordered_list_marker(
    ty: OrderedListType,
    trailing: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::ordered_list_marker(ty as u8, &cl(&trailing), &c, s)
}
/// `unorderedMarkersFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.unorderedMarkersFn")]
pub fn unordered_markers_fn(c: ParserContext, s: ParserState) -> ParserState {
    d::unordered_markers_fn(&c, s)
}
/// `numberingFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.numberingFn")]
pub fn numbering_fn(c: ParserContext, s: ParserState) -> ParserState {
    d::numbering_fn(&c, s)
}

// Part 3.

/// `inlineTextCharFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.inlineTextCharFn", boxed)]
pub fn inline_text_char_fn(c: &ParserContext, s: ParserState) -> ParserState {
    d::inline_text_char_fn(c, s)
}
/// `blockOpenerFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn")]
pub fn block_opener_fn(c: ParserContext, s: ParserState) -> ParserState {
    d::block_opener_fn(&c, s)
}
/// `valFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.valFn")]
pub fn val_fn(trailing: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::val_fn(&cl(&trailing), &c, s)
}
/// `recoverBlockAtErrPos`.
#[lean_obj::lean_export("Lean.Doc.Parser.recoverBlockAtErrPos")]
pub fn recover_block_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_block_at_err_pos(&cl(&p), &c, s)
}
/// `lineContinues`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.lineContinues",
    boxed
)]
pub fn line_continues(c: ParserContext, s: ParserState) -> bool {
    d::line_continues(&c, &s)
}
/// `blockTailWs`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockTailWs", boxed)]
pub fn block_tail_ws(allow_newlines: bool, c: ParserContext, s: ParserState) -> ParserState {
    d::block_tail_ws(allow_newlines, &c, s)
}
/// `valFn.onOneLine`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.valFn.onOneLine",
    boxed
)]
pub fn val_fn_on_one_line(start: PosRaw, c: &ParserContext, s: ParserState) -> ParserState {
    d::on_one_line_entry(pos_usize(&start), c, s)
}
/// `withCurrentStackSize`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.withCurrentStackSize")]
pub fn with_current_stack_size(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_current_stack_size(&cl(&p), &c, s)
}
/// `skipChFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipChFn", boxed)]
pub fn skip_ch_fn(ch: char, c: &ParserContext, s: ParserState) -> ParserState {
    d::skip_ch_fn(ch as u32, c, s)
}
/// `skipToNewline`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipToNewline",
    boxed
)]
pub fn skip_to_newline(c: &ParserContext, s: ParserState) -> ParserState {
    d::skip_to_newline(c, s)
}
/// `skipRestOfLine`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipRestOfLine")]
pub fn skip_rest_of_line(c: ParserContext, s: ParserState) -> ParserState {
    d::skip_rest_of_line(&c, s)
}
/// `skipBlock`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock")]
pub fn skip_block(c: ParserContext, s: ParserState) -> ParserState {
    d::skip_block(&c, s)
}
/// `skipBlock.nonEmptyLine`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock.nonEmptyLine")]
pub fn skip_block_non_empty_line(c: ParserContext, s: ParserState) -> ParserState {
    d::non_empty_line_entry(&c, s)
}
/// `recoverPendingError`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverPendingError")]
pub fn recover_pending_error(recover: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_pending_error(&cl(&recover), &c, s)
}
/// `recoverAtErrPos`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverAtErrPos")]
pub fn recover_at_err_pos(p: Obj, recover: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_at_err_pos(&cl(&p), &cl(&recover), &c, s)
}
/// `recoverWsAtErrPos`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverWsAtErrPos")]
pub fn recover_ws_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_ws_at_err_pos(&cl(&p), &c, s)
}
/// `recoverNonSpaceAtErrPos`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverNonSpaceAtErrPos")]
pub fn recover_non_space_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_non_space_at_err_pos(&cl(&p), &c, s)
}
/// `recoverEol`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverEol")]
pub fn recover_eol(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_eol(&cl(&p), &c, s)
}
/// `recoverEolAtErrPos`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverEolAtErrPos")]
pub fn recover_eol_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_eol_at_err_pos(&cl(&p), &c, s)
}
/// `recoverLineAtErrPos`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverLineAtErrPos")]
pub fn recover_line_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_line_at_err_pos(&cl(&p), &c, s)
}
/// `closeRefNameWith`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.closeRefNameWith")]
pub fn close_ref_name_with(closer: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::close_ref_name_with(&closer, &c, s)
}
/// `closeRefName`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.closeRefName")]
pub fn close_ref_name(c: ParserContext, s: ParserState) -> ParserState {
    d::close_ref_name(&c, s)
}

// Part 4.

use lean_obj::LArray;

/// `argEndWs`.
#[lean_obj::lean_export("Lean.Doc.Parser.argEndWs", boxed)]
pub fn arg_end_ws(c: &ParserContext, s: ParserState) -> ParserState {
    d::arg_end_ws(c, s)
}
/// `argFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.argFn")]
pub fn arg_fn(tail: Obj, closes: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::arg_fn(&cl(&tail), &cl(&closes), &c, s)
}
/// `argsFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.argsFn")]
pub fn args_fn(tail: Obj, closes: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::args_fn(&cl(&tail), &cl(&closes), &c, s)
}
/// `nameAndArgsFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.nameAndArgsFn")]
pub fn name_and_args_fn(tail: Obj, closes: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::name_and_args_fn(&cl(&tail), &cl(&closes), &c, s)
}
/// `recoverArgAtErrPos`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverArgAtErrPos")]
pub fn recover_arg_at_err_pos(
    closes: Obj,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::recover_arg_at_err_pos(&cl(&closes), &cl(&p), &c, s)
}
/// `recoverEolWithAtErrPos`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverEolWithAtErrPos",
    boxed
)]
pub fn recover_eol_with_at_err_pos(
    stxs: &LArray<Syntax>,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::recover_eol_with_at_err_pos(stxs, &cl(&p), &c, s)
}
/// `recoverSkip`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverSkip")]
pub fn recover_skip(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_skip(&cl(&p), &c, s)
}
/// `recoverHereWith`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverHereWith")]
pub fn recover_here_with(
    stxs: LArray<Syntax>,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::recover_here_with(&stxs, &cl(&p), &c, s)
}
/// `argFn.flag`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.argFn.flag")]
pub fn arg_fn_flag(tail: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::arg_parts::flag(&cl(&tail), &c, s)
}
/// `argFn.flagName`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.argFn.flagName")]
pub fn arg_fn_flag_name(c: ParserContext, s: ParserState) -> ParserState {
    d::arg_parts::flag_name(&c, s)
}
/// `argFn.noSpace`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.argFn.noSpace",
    boxed
)]
pub fn arg_fn_no_space(c: &ParserContext, s: ParserState) -> ParserState {
    d::arg_parts::no_space(c, s)
}
/// `argFn.potentiallyNamed`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.argFn.potentiallyNamed")]
pub fn arg_fn_potentially_named(
    tail: Obj,
    ini_sz: Nat,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::arg_parts::potentially_named(&cl(&tail), usize_of(&ini_sz), &c, s)
}
/// `argFn.recovering`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.argFn.recovering")]
pub fn arg_fn_recovering(
    closes: Obj,
    ini_sz: Nat,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::arg_parts::recovering(&cl(&closes), usize_of(&ini_sz), &cl(&p), &c, s)
}
/// `argFn.withParens`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.argFn.withParens")]
pub fn arg_fn_with_parens(
    tail: Obj,
    closes: Obj,
    ini_sz: Nat,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::arg_parts::with_parens(&cl(&tail), &cl(&closes), usize_of(&ini_sz), &c, s)
}
/// `guardSameLine`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.guardSameLine",
    boxed
)]
pub fn guard_same_line(c: &ParserContext, s: ParserState) -> ParserState {
    d::guard_same_line(c, s)
}
/// `nameArgWhitespace`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.nameArgWhitespace",
    boxed
)]
pub fn name_arg_whitespace(c: &ParserContext, s: ParserState) -> ParserState {
    d::name_arg_whitespace(c, s)
}
/// `refNameFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.refNameFn")]
pub fn ref_name_fn(description: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::ref_name_fn(&description, &c, s)
}
/// `newlineOrUnexpected`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.newlineOrUnexpected",
    boxed
)]
pub fn newline_or_unexpected(msg: LString, c: &ParserContext, s: ParserState) -> ParserState {
    d::newline_or_unexpected(&msg, c, s)
}

// Part 5.

use lean_types::lean::doc_string::parser::InlineCtxt;

/// `emphFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.emphFn")]
pub fn emph_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::emph_fn(&ctxt, &c, s)
}
/// `boldFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.boldFn")]
pub fn bold_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::bold_fn(&ctxt, &c, s)
}
/// `codeFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.codeFn")]
pub fn code_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::code_fn(&ctxt, &c, s)
}
/// `mathFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.mathFn")]
pub fn math_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::math_fn(&ctxt, &c, s)
}
/// `textFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.textFn")]
pub fn text_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::text_fn(&ctxt, &c, s)
}
/// `linkFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.linkFn")]
pub fn link_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::link_fn(&ctxt, &c, s)
}
/// `footnoteFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.footnoteFn")]
pub fn footnote_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::footnote_fn(&ctxt, &c, s)
}
/// `imageFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.imageFn")]
pub fn image_fn(tail: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::image_fn(&cl(&tail), &c, s)
}
/// `roleFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.roleFn")]
pub fn role_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::role_fn(&ctxt, &c, s)
}
/// `delimitedInlineFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.delimitedInlineFn")]
pub fn delimited_inline_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::delimited_inline_fn(&ctxt, &c, s)
}
/// `inlineFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.inlineFn")]
pub fn inline_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::inline_fn(&ctxt, &c, s)
}
/// `textLineFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.textLineFn", boxed)]
pub fn text_line_fn(
    ctxt: InlineCtxt,
    record_trailing: bool,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::text_line_fn(&ctxt, record_trailing, &c, s)
}
/// `codeBoundarySpacesToWs`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.codeBoundarySpacesToWs")]
pub fn code_boundary_spaces_to_ws(c: ParserContext, s: ParserState) -> ParserState {
    d::code_boundary_spaces_to_ws(&c, s)
}
/// `linebreakFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.linebreakFn", boxed)]
pub fn linebreak_fn(ctxt: &InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::linebreak_fn(ctxt, &c, s)
}
/// `notInLink`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.notInLink", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
pub fn not_in_link(ctxt: &InlineCtxt, _c: &ParserContext, s: ParserState) -> ParserState {
    d::not_in_link(ctxt, s)
}
/// `InlineCtxt.inner`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.InlineCtxt.inner")]
pub fn inline_ctxt_inner(ctxt: InlineCtxt) -> InlineCtxt {
    d::inline_ctxt_inner(&ctxt)
}
/// `linkTargetFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.linkTargetFn")]
pub fn link_target_fn(tail: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::link_target_fn(&cl(&tail), &c, s)
}
/// `linkTargetFn.notUrlEnd`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.linkTargetFn.notUrlEnd")]
pub fn link_target_fn_not_url_end(c: ParserContext, s: ParserState) -> ParserState {
    d::inline_parts::not_url_end(&c, s)
}
/// `codeFn.codeContentsFn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.codeFn.codeContentsFn")]
pub fn code_fn_code_contents_fn(max_count: Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::inline_parts::code_contents_fn(usize_of(&max_count), &c, s)
}
/// `codeFn.codeLine`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.codeFn.codeLine")]
pub fn code_fn_code_line(
    ctxt: InlineCtxt,
    max_count: Nat,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::inline_parts::code_line(&ctxt, usize_of(&max_count), &c, s)
}

// Part 6.

use lean_types::lean::data::position::FileMap;
use lean_types::lean::doc_string::parser::BlockCtxt;

/// `BlockCtxt.forDocString`.
#[lean_obj::lean_export("Lean.Doc.Parser.BlockCtxt.forDocString", boxed)]
pub fn block_ctxt_for_doc_string(
    text: FileMap,
    open_pos: &PosRaw,
    start: PosRaw,
    end: PosRaw,
) -> BlockCtxt {
    d::block_ctxt_for_doc_string(
        &text,
        pos_usize(open_pos),
        pos_usize(&start),
        pos_usize(&end),
    )
}
/// `blockTrailingWs`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockTrailingWs",
    boxed
)]
pub fn block_trailing_ws(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    d::block_trailing_ws(ctxt, c, s)
}
/// `blockSepFallback`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockSepFallback",
    boxed
)]
pub fn block_sep_fallback(base: &Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::block_sep_fallback(usize_of(base), &c, s)
}
/// `minContentIndent?`.
#[lean_obj::lean_export("Lean.Doc.Parser.minContentIndent?")]
pub fn min_content_indent_q(text: FileMap, start: PosRaw, end: PosRaw) -> lean_types::Option<Nat> {
    lean_types::Option::from_option(
        d::min_content_indent(&text, pos_usize(&start), pos_usize(&end)).map(Nat::small),
    )
}
/// `docStringBaseColumn`.
#[lean_obj::lean_export("Lean.Doc.Parser.docStringBaseColumn", boxed)]
pub fn doc_string_base_column(text: FileMap, open_pos: &PosRaw, start: PosRaw, end: PosRaw) -> Nat {
    Nat::small(d::doc_string_base_column(
        &text,
        pos_usize(open_pos),
        pos_usize(&start),
        pos_usize(&end),
    ))
}
/// `atDocStart`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atDocStart", boxed)]
pub fn at_doc_start(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_doc_start(ctxt, &c, pos_usize(p))
}
/// `atBolAt`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBolAt", boxed)]
pub fn at_bol_at(ctxt: &BlockCtxt, c: ParserContext, p: PosRaw) -> bool {
    d::at_bol_at(ctxt, &c, pos_usize(&p))
}
/// `atBol`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBol", boxed)]
pub fn at_bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> bool {
    d::at_bol(ctxt, &c, &s)
}
/// `atBaseColumn`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.atBaseColumn", boxed)]
pub fn at_base_column(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_base_column(ctxt, &c, pos_usize(p))
}
/// `bol`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.bol", boxed)]
pub fn bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::bol(ctxt, &c, s)
}
/// `bolThen`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.bolThen", boxed)]
pub fn bol_then(
    ctxt: &BlockCtxt,
    p: Obj,
    description: LString,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::bol_then(ctxt, &cl(&p), &description, &c, s)
}

// Part 7.

/// `lookaheadOrderedListMarker`.
#[lean_obj::lean_export("Lean.Doc.Parser.lookaheadOrderedListMarker")]
pub fn lookahead_ordered_list_marker(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::lookahead_ordered_list_marker(&cl(&p), &c, s)
}
/// `lookaheadUnorderedListMarker`.
#[lean_obj::lean_export("Lean.Doc.Parser.lookaheadUnorderedListMarker")]
pub fn lookahead_unordered_list_marker(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::lookahead_unordered_list_marker(&cl(&p), &c, s)
}
/// `setStartLeading`.
#[lean_obj::lean_export("Lean.Doc.Parser.setStartLeading")]
pub fn set_start_leading(start: PosRaw, stx: Syntax) -> Syntax {
    d::set_start_leading(&start, stx)
}
/// `skipUntilDedent`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipUntilDedent")]
pub fn skip_until_dedent(indent: Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::skip_until_dedent(&indent, &c, s)
}
/// `recoverUnindent`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.recoverUnindent")]
pub fn recover_unindent(
    indent: Nat,
    p: Obj,
    finish: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::recover_unindent(&indent, &cl(&p), &cl(&finish), &c, s)
}

// Part 8.

use lean_types::lean::doc_string::parser::ListStyle;

/// `listItemFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.listItemFn")]
pub fn list_item_fn(
    ctxt: BlockCtxt,
    style: ListStyle,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::list_item_fn(&ctxt, &style, &c, s)
}

macro_rules! block_entries {
    ($( $(#[$doc:meta])* $name:ident => $target:path; )*) => {
        $( $(#[$doc])* pub fn $name(ctxt: BlockCtxt, c: ParserContext, s: ParserState) -> ParserState { $target(&ctxt, &c, s) } )*
    };
}

block_entries! {
    /// `descItemFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.descItemFn")] desc_item_fn => d::desc_item_fn;
    /// `blockquoteFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockquoteFn")] blockquote_fn => d::blockquote_fn;
    /// `unorderedListFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.unorderedListFn")] unordered_list_fn => d::unordered_list_fn;
    /// `orderedListFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.orderedListFn")] ordered_list_fn => d::ordered_list_fn;
    /// `definitionListFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.definitionListFn")] definition_list_fn => d::definition_list_fn;
    /// `paraFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.paraFn")] para_fn => d::para_fn;
    /// `headerFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.headerFn")] header_fn => d::header_fn;
    /// `codeBlockFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.codeBlockFn")] code_block_fn => d::code_block_fn;
    /// `directiveFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.directiveFn")] directive_fn => d::directive_fn;
    /// `blockCommandFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockCommandFn")] block_command_fn => d::block_command_fn;
    /// `linkRefFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.linkRefFn")] link_ref_fn => d::link_ref_fn;
    /// `footnoteRefFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.footnoteRefFn")] footnote_ref_fn => d::footnote_ref_fn;
    /// `blockFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blockFn")] block_fn => d::block_fn;
    /// `blocksFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blocksFn")] blocks_fn => d::blocks_fn;
    /// `blocks1Fn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.blocks1Fn")] blocks1_fn => d::blocks1_fn;
    /// `documentFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.documentFn")] document_fn => d::document_fn;
    /// `metadataBlockFn`.
    #[lean_obj::lean_export("Lean.Doc.Parser.metadataBlockFn")] metadata_block_fn => d::metadata_block_fn;
    /// `earlyStopErrorFn`.
    #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.earlyStopErrorFn")] early_stop_error_fn => d::early_stop_error_fn;
}

// Part 9.

use lean_types::lean::parser::types::Parser;

/// `ifVersoFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoFn")]
pub fn if_verso_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_fn(&cl(&a), &cl(&b), &c, s)
}
/// `ifVerso`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVerso")]
pub fn if_verso(a: Parser, b: Parser) -> Parser {
    d::if_verso(&a, &b)
}
/// `ifVersoModuleDocsFn`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoModuleDocsFn")]
pub fn if_verso_module_docs_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_module_docs_fn(&cl(&a), &cl(&b), &c, s)
}
/// `ifVersoModuleDocs`.
#[lean_obj::lean_export("Lean.Doc.Parser.ifVersoModuleDocs")]
pub fn if_verso_module_docs(a: Parser, b: Parser) -> Parser {
    d::if_verso_module_docs(&a, &b)
}
/// `withoutVersoSyntax`.
#[lean_obj::lean_export("Lean.Doc.Parser.withoutVersoSyntax")]
pub fn without_verso_syntax(p: Parser) -> Parser {
    d::without_verso_syntax(&p)
}
/// `isGrowableVersoDelimiter`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.isGrowableVersoDelimiter",
    boxed
)]
pub fn is_growable_verso_delimiter(ch: char) -> bool {
    d::is_growable_verso_delimiter(ch as u32)
}

/// `strFn._lam_1` (src/Lean/DocString/Parser.lean:594), the second function `strFn` passes to
/// `asTokenFn` (its closed pap): `fun _ s => s`.
#[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.strFn._lam_1", boxed)]
pub fn str_fn_lam_1(_c: &lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::import! {
        pap fn p_l_private_lean_docstring_parser_0_lean_doc_parser_strfn_lam_1_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_DocString_Parser_0__Lean_Doc_Parser_strFn___lam__1___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn._lam_1._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_blockopenerfn_lam_1_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_1._boxed_const_1" = { let x_1 = 62u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn._lam_3._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_blockopenerfn_lam_3_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_3._boxed_const_1" = { let x_1 = 96u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.blockOpenerFn._lam_4._closed_3._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_blockopenerfn_lam_4_closed_3_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_4._closed_3._boxed_const_1" = { let x_1 = 58u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.headerFn._lam_6._closed_1._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_headerfn_lam_6_closed_1_boxed_const_1 "Lean.Doc.Parser.headerFn._lam_6._closed_1._boxed_const_1" = { let x_1 = 35u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.instInhabitedInlineCtxt", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_instinhabitedinlinectxt "Lean.Doc.Parser.instInhabitedInlineCtxt" = { c_l_lean_doc_parser_instinhabitedinlinectxt_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.instInhabitedInlineCtxt.default", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_instinhabitedinlinectxt_default "Lean.Doc.Parser.instInhabitedInlineCtxt.default" = {
        let v187_x_1 = nat(0);
        let v187_x_2 = obj(p_l_private_lean_docstring_parser_0_lean_doc_parser_strfn_lam_1_boxed_0());
        let v187_x_3 = 0u8;
        let v187_x_4 = boxed(0);
        let v187_x_5 = 1u8;
        ctor(0, [v187_x_4.clone(), v187_x_4.clone(), v187_x_2.clone(), v187_x_1.clone()], 2).u8(0, v187_x_5).u8(1, v187_x_3).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.linkFn._lam_0._closed_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_linkfn_lam_0_closed_0_boxed_const_1 "Lean.Doc.Parser.linkFn._lam_0._closed_0._boxed_const_1" = { let x_1 = 94u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Parser.roleFn._lam_1._closed_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_lean_doc_parser_rolefn_lam_1_closed_0_boxed_const_1 "Lean.Doc.Parser.roleFn._lam_1._closed_0._boxed_const_1" = { let x_1 = 123u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockCommandFn.intro._lam_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_blockcommandfn_intro_lam_0_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockCommandFn.intro._lam_0._boxed_const_1" = {
        let x_1 = 125u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.emphLike._lam_3._closed_1._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_emphlike_lam_3_closed_1_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.emphLike._lam_3._closed_1._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._closed_0._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_rolefn_bracketed_closed_0_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._closed_0._boxed_const_1" = {
        let x_1 = 91u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._lam_2._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_rolefn_bracketed_lam_2_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._lam_2._boxed_const_1" = {
        let x_1 = 93u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock.nonEmptyLine._closed_2._boxed_const_1", module = "Lean.DocString.Parser")] pub c_l_private_lean_docstring_parser_0_lean_doc_parser_skipblock_nonemptyline_closed_2_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock.nonEmptyLine._closed_2._boxed_const_1" = {
        let x_1 = 10u32;
        boxed(x_1 as usize)
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "doc_entries/derived.rs"]
pub mod derived;
