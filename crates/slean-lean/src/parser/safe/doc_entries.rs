//! Port entries of `Lean.DocString.Parser` (`# pending` in ports.txt until their batch's landing gate),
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

// Part 2.

use lean_types::lean::doc_string::parser::{OrderedListType, UnorderedListType};
use lean_types::lean::parser::types::{Error, InputContext};

/// `unterminatedError`.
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
pub fn find_char_seq_end(ictx: &InputContext, ch: char, p: PosRaw) -> PosRaw {
    pos(d::find_char_seq_end(ictx, ch as u32, pos_usize(&p)))
}
/// `longerBackticks?`.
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
pub fn unclosed_code_error(
    c: ParserContext,
    open_pos: PosRaw,
    open_stop: PosRaw,
    count: Nat,
) -> Error {
    d::unclosed_code_error(&c, &open_pos, &open_stop, usize_of(&count))
}
/// `unterminatedDelimiterAtEnd`.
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
pub fn at_block_start(c: ParserContext, s: &ParserState) -> bool {
    d::at_block_start(&c, s)
}
/// `onlyBlockOpeners`.
pub fn only_block_openers(c: ParserContext, s: ParserState) -> ParserState {
    d::only_block_openers(&c, s)
}
/// `nl`.
pub fn nl(c: &ParserContext, s: ParserState) -> ParserState {
    d::nl(c, s)
}
/// `lineEnd`.
pub fn line_end(c: &ParserContext, s: ParserState) -> ParserState {
    d::line_end(c, s)
}
/// `pushMissing`.
pub fn push_missing(c: &ParserContext, s: ParserState) -> ParserState {
    d::push_missing(c, s)
}
/// `strFn`.
pub fn str_fn(str: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::str_fn(&str, &c, s)
}
/// `unorderedListMarker`.
pub fn unordered_list_marker(
    ty: UnorderedListType,
    trailing: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::unordered_list_marker(ty as u8, &cl(&trailing), &c, s)
}
/// `orderedListMarker`.
pub fn ordered_list_marker(
    ty: OrderedListType,
    trailing: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::ordered_list_marker(ty as u8, &cl(&trailing), &c, s)
}
/// `unorderedMarkersFn`.
pub fn unordered_markers_fn(c: ParserContext, s: ParserState) -> ParserState {
    d::unordered_markers_fn(&c, s)
}
/// `numberingFn`.
pub fn numbering_fn(c: ParserContext, s: ParserState) -> ParserState {
    d::numbering_fn(&c, s)
}

// Part 3.

/// `inlineTextCharFn`.
pub fn inline_text_char_fn(c: &ParserContext, s: ParserState) -> ParserState {
    d::inline_text_char_fn(c, s)
}
/// `blockOpenerFn`.
pub fn block_opener_fn(c: ParserContext, s: ParserState) -> ParserState {
    d::block_opener_fn(&c, s)
}
/// `valFn`.
pub fn val_fn(trailing: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::val_fn(&cl(&trailing), &c, s)
}
/// `recoverBlockAtErrPos`.
pub fn recover_block_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_block_at_err_pos(&cl(&p), &c, s)
}
/// `lineContinues`.
pub fn line_continues(c: ParserContext, s: ParserState) -> bool {
    d::line_continues(&c, &s)
}
/// `blockTailWs`.
pub fn block_tail_ws(allow_newlines: bool, c: ParserContext, s: ParserState) -> ParserState {
    d::block_tail_ws(allow_newlines, &c, s)
}
/// `valFn.onOneLine`.
pub fn val_fn_on_one_line(start: PosRaw, c: &ParserContext, s: ParserState) -> ParserState {
    d::on_one_line_entry(pos_usize(&start), c, s)
}
/// `withCurrentStackSize`.
pub fn with_current_stack_size(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::with_current_stack_size(&cl(&p), &c, s)
}
/// `skipChFn`.
pub fn skip_ch_fn(ch: char, c: &ParserContext, s: ParserState) -> ParserState {
    d::skip_ch_fn(ch as u32, c, s)
}
/// `skipToNewline`.
pub fn skip_to_newline(c: &ParserContext, s: ParserState) -> ParserState {
    d::skip_to_newline(c, s)
}
/// `skipRestOfLine`.
pub fn skip_rest_of_line(c: ParserContext, s: ParserState) -> ParserState {
    d::skip_rest_of_line(&c, s)
}
/// `skipBlock`.
pub fn skip_block(c: ParserContext, s: ParserState) -> ParserState {
    d::skip_block(&c, s)
}
/// `skipBlock.nonEmptyLine`.
pub fn skip_block_non_empty_line(c: ParserContext, s: ParserState) -> ParserState {
    d::non_empty_line_entry(&c, s)
}
/// `recoverPendingError`.
pub fn recover_pending_error(recover: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_pending_error(&cl(&recover), &c, s)
}
/// `recoverAtErrPos`.
pub fn recover_at_err_pos(p: Obj, recover: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_at_err_pos(&cl(&p), &cl(&recover), &c, s)
}
/// `recoverWsAtErrPos`.
pub fn recover_ws_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_ws_at_err_pos(&cl(&p), &c, s)
}
/// `recoverNonSpaceAtErrPos`.
pub fn recover_non_space_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_non_space_at_err_pos(&cl(&p), &c, s)
}
/// `recoverEol`.
pub fn recover_eol(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_eol(&cl(&p), &c, s)
}
/// `recoverEolAtErrPos`.
pub fn recover_eol_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_eol_at_err_pos(&cl(&p), &c, s)
}
/// `recoverLineAtErrPos`.
pub fn recover_line_at_err_pos(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_line_at_err_pos(&cl(&p), &c, s)
}
/// `closeRefNameWith`.
pub fn close_ref_name_with(closer: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::close_ref_name_with(&closer, &c, s)
}
/// `closeRefName`.
pub fn close_ref_name(c: ParserContext, s: ParserState) -> ParserState {
    d::close_ref_name(&c, s)
}

// Part 4.

use lean_obj::LArray;

/// `argEndWs`.
pub fn arg_end_ws(c: &ParserContext, s: ParserState) -> ParserState {
    d::arg_end_ws(c, s)
}
/// `argFn`.
pub fn arg_fn(tail: Obj, closes: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::arg_fn(&cl(&tail), &cl(&closes), &c, s)
}
/// `argsFn`.
pub fn args_fn(tail: Obj, closes: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::args_fn(&cl(&tail), &cl(&closes), &c, s)
}
/// `nameAndArgsFn`.
pub fn name_and_args_fn(tail: Obj, closes: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::name_and_args_fn(&cl(&tail), &cl(&closes), &c, s)
}
/// `recoverArgAtErrPos`.
pub fn recover_arg_at_err_pos(
    closes: Obj,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::recover_arg_at_err_pos(&cl(&closes), &cl(&p), &c, s)
}
/// `recoverEolWithAtErrPos`.
pub fn recover_eol_with_at_err_pos(
    stxs: &LArray<Syntax>,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::recover_eol_with_at_err_pos(stxs, &cl(&p), &c, s)
}
/// `recoverSkip`.
pub fn recover_skip(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::recover_skip(&cl(&p), &c, s)
}
/// `recoverHereWith`.
pub fn recover_here_with(
    stxs: LArray<Syntax>,
    p: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::recover_here_with(&stxs, &cl(&p), &c, s)
}
/// `argFn.flag`.
pub fn arg_fn_flag(tail: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::arg_parts::flag(&cl(&tail), &c, s)
}
/// `argFn.flagName`.
pub fn arg_fn_flag_name(c: ParserContext, s: ParserState) -> ParserState {
    d::arg_parts::flag_name(&c, s)
}
/// `argFn.noSpace`.
pub fn arg_fn_no_space(c: &ParserContext, s: ParserState) -> ParserState {
    d::arg_parts::no_space(c, s)
}
/// `argFn.potentiallyNamed`.
pub fn arg_fn_potentially_named(
    tail: Obj,
    ini_sz: Nat,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::arg_parts::potentially_named(&cl(&tail), usize_of(&ini_sz), &c, s)
}
/// `argFn.recovering`.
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
pub fn guard_same_line(c: &ParserContext, s: ParserState) -> ParserState {
    d::guard_same_line(c, s)
}
/// `nameArgWhitespace`.
pub fn name_arg_whitespace(c: &ParserContext, s: ParserState) -> ParserState {
    d::name_arg_whitespace(c, s)
}
/// `refNameFn`.
pub fn ref_name_fn(description: LString, c: ParserContext, s: ParserState) -> ParserState {
    d::ref_name_fn(&description, &c, s)
}
/// `newlineOrUnexpected`.
pub fn newline_or_unexpected(msg: LString, c: &ParserContext, s: ParserState) -> ParserState {
    d::newline_or_unexpected(&msg, c, s)
}

// Part 5.

use lean_types::lean::doc_string::parser::InlineCtxt;

/// `emphFn`.
pub fn emph_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::emph_fn(&ctxt, &c, s)
}
/// `boldFn`.
pub fn bold_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::bold_fn(&ctxt, &c, s)
}
/// `codeFn`.
pub fn code_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::code_fn(&ctxt, &c, s)
}
/// `mathFn`.
pub fn math_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::math_fn(&ctxt, &c, s)
}
/// `textFn`.
pub fn text_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::text_fn(&ctxt, &c, s)
}
/// `linkFn`.
pub fn link_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::link_fn(&ctxt, &c, s)
}
/// `footnoteFn`.
pub fn footnote_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::footnote_fn(&ctxt, &c, s)
}
/// `imageFn`.
pub fn image_fn(tail: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::image_fn(&cl(&tail), &c, s)
}
/// `roleFn`.
pub fn role_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::role_fn(&ctxt, &c, s)
}
/// `delimitedInlineFn`.
pub fn delimited_inline_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::delimited_inline_fn(&ctxt, &c, s)
}
/// `inlineFn`.
pub fn inline_fn(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::inline_fn(&ctxt, &c, s)
}
/// `textLineFn`.
pub fn text_line_fn(
    ctxt: InlineCtxt,
    record_trailing: bool,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    d::text_line_fn(&ctxt, record_trailing, &c, s)
}
/// `codeBoundarySpacesToWs`.
pub fn code_boundary_spaces_to_ws(c: ParserContext, s: ParserState) -> ParserState {
    d::code_boundary_spaces_to_ws(&c, s)
}
/// `linebreakFn`.
pub fn linebreak_fn(ctxt: &InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::linebreak_fn(ctxt, &c, s)
}
/// `notInLink`.
pub fn not_in_link(ctxt: &InlineCtxt, _c: &ParserContext, s: ParserState) -> ParserState {
    d::not_in_link(ctxt, s)
}
/// `InlineCtxt.inner`.
pub fn inline_ctxt_inner(ctxt: InlineCtxt) -> InlineCtxt {
    d::inline_ctxt_inner(&ctxt)
}
/// `linkTargetFn`.
pub fn link_target_fn(tail: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::link_target_fn(&cl(&tail), &c, s)
}
/// `linkTargetFn.notUrlEnd`.
pub fn link_target_fn_not_url_end(c: ParserContext, s: ParserState) -> ParserState {
    d::inline_parts::not_url_end(&c, s)
}
/// `codeFn.codeContentsFn`.
pub fn code_fn_code_contents_fn(max_count: Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::inline_parts::code_contents_fn(usize_of(&max_count), &c, s)
}
/// `codeFn.codeLine`.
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
pub fn block_trailing_ws(ctxt: &BlockCtxt, c: &ParserContext, s: ParserState) -> ParserState {
    d::block_trailing_ws(ctxt, c, s)
}
/// `blockSepFallback`.
pub fn block_sep_fallback(base: &Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::block_sep_fallback(usize_of(base), &c, s)
}
/// `minContentIndent`.
pub fn min_content_indent(text: FileMap, start: PosRaw, end: PosRaw, init: Nat) -> Nat {
    Nat::small(d::min_content_indent(
        &text,
        pos_usize(&start),
        pos_usize(&end),
        usize_of(&init),
    ))
}
/// `atDocStart`.
pub fn at_doc_start(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_doc_start(ctxt, &c, pos_usize(p))
}
/// `atBolAt`.
pub fn at_bol_at(ctxt: &BlockCtxt, c: ParserContext, p: PosRaw) -> bool {
    d::at_bol_at(ctxt, &c, pos_usize(&p))
}
/// `atBol`.
pub fn at_bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> bool {
    d::at_bol(ctxt, &c, &s)
}
/// `atBaseColumn`.
pub fn at_base_column(ctxt: &BlockCtxt, c: ParserContext, p: &PosRaw) -> bool {
    d::at_base_column(ctxt, &c, pos_usize(p))
}
/// `bol`.
pub fn bol(ctxt: &BlockCtxt, c: ParserContext, s: ParserState) -> ParserState {
    d::bol(ctxt, &c, s)
}
/// `bolThen`.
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
pub fn lookahead_ordered_list_marker(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::lookahead_ordered_list_marker(&cl(&p), &c, s)
}
/// `lookaheadUnorderedListMarker`.
pub fn lookahead_unordered_list_marker(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::lookahead_unordered_list_marker(&cl(&p), &c, s)
}
/// `setStartLeading`.
pub fn set_start_leading(start: PosRaw, stx: Syntax) -> Syntax {
    d::set_start_leading(&start, stx)
}
/// `skipUntilDedent`.
pub fn skip_until_dedent(indent: Nat, c: ParserContext, s: ParserState) -> ParserState {
    d::skip_until_dedent(&indent, &c, s)
}
/// `recoverUnindent`.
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
    desc_item_fn => d::desc_item_fn;
    /// `blockquoteFn`.
    blockquote_fn => d::blockquote_fn;
    /// `unorderedListFn`.
    unordered_list_fn => d::unordered_list_fn;
    /// `orderedListFn`.
    ordered_list_fn => d::ordered_list_fn;
    /// `definitionListFn`.
    definition_list_fn => d::definition_list_fn;
    /// `paraFn`.
    para_fn => d::para_fn;
    /// `headerFn`.
    header_fn => d::header_fn;
    /// `codeBlockFn`.
    code_block_fn => d::code_block_fn;
    /// `directiveFn`.
    directive_fn => d::directive_fn;
    /// `blockCommandFn`.
    block_command_fn => d::block_command_fn;
    /// `linkRefFn`.
    link_ref_fn => d::link_ref_fn;
    /// `footnoteRefFn`.
    footnote_ref_fn => d::footnote_ref_fn;
    /// `blockFn`.
    block_fn => d::block_fn;
    /// `blocksFn`.
    blocks_fn => d::blocks_fn;
    /// `blocks1Fn`.
    blocks1_fn => d::blocks1_fn;
    /// `documentFn`.
    document_fn => d::document_fn;
    /// `metadataBlockFn`.
    metadata_block_fn => d::metadata_block_fn;
    /// `earlyStopErrorFn`.
    early_stop_error_fn => d::early_stop_error_fn;
}

// Part 9.

use lean_types::lean::parser::types::Parser;

/// `ifVersoFn`.
pub fn if_verso_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_fn(&cl(&a), &cl(&b), &c, s)
}
/// `ifVerso`.
pub fn if_verso(a: Parser, b: Parser) -> Parser {
    d::if_verso(&a, &b)
}
/// `ifVersoModuleDocsFn`.
pub fn if_verso_module_docs_fn(a: Obj, b: Obj, c: ParserContext, s: ParserState) -> ParserState {
    d::if_verso_module_docs_fn(&cl(&a), &cl(&b), &c, s)
}
/// `ifVersoModuleDocs`.
pub fn if_verso_module_docs(a: Parser, b: Parser) -> Parser {
    d::if_verso_module_docs(&a, &b)
}
/// `withoutVersoSyntax`.
pub fn without_verso_syntax(p: Parser) -> Parser {
    d::without_verso_syntax(&p)
}
/// `isGrowableVersoDelimiter`.
pub fn is_growable_verso_delimiter(ch: char) -> bool {
    d::is_growable_verso_delimiter(ch as u32)
}

/// `strFn._lam_1` (src/Lean/DocString/Parser.lean:594), the second function `strFn` passes to
/// `asTokenFn` (its closed pap): `fun _ s => s`.
pub fn str_fn_lam_1(_c: &lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::import! {
        pap fn p_l_private_lean_docstring_parser_0_lean_doc_parser_strfn_lam_1_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_DocString_Parser_0__Lean_Doc_Parser_strFn___lam__1___boxed" / 2;
    }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_blockopenerfn_lam_1_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_1._boxed_const_1" = { let x_1 = 62u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_blockopenerfn_lam_3_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_3._boxed_const_1" = { let x_1 = 96u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_blockopenerfn_lam_4_closed_3_boxed_const_1 "Lean.Doc.Parser.blockOpenerFn._lam_4._closed_3._boxed_const_1" = { let x_1 = 58u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_headerfn_lam_6_closed_1_boxed_const_1 "Lean.Doc.Parser.headerFn._lam_6._closed_1._boxed_const_1" = { let x_1 = 35u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_instinhabitedinlinectxt "Lean.Doc.Parser.instInhabitedInlineCtxt" = { c_l_lean_doc_parser_instinhabitedinlinectxt_default() } }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_instinhabitedinlinectxt_default "Lean.Doc.Parser.instInhabitedInlineCtxt.default" = {
        let v187_x_1 = nat(0);
        let v187_x_2 = obj(p_l_private_lean_docstring_parser_0_lean_doc_parser_strfn_lam_1_boxed_0());
        let v187_x_3 = 0u8;
        let v187_x_4 = boxed(0);
        let v187_x_5 = 1u8;
        ctor(0, [v187_x_4.clone(), v187_x_4.clone(), v187_x_2.clone(), v187_x_1.clone()], 2).u8(0, v187_x_5).u8(1, v187_x_3).finish()
    } }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_linkfn_lam_0_closed_0_boxed_const_1 "Lean.Doc.Parser.linkFn._lam_0._closed_0._boxed_const_1" = { let x_1 = 94u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { pub c_l_lean_doc_parser_rolefn_lam_1_closed_0_boxed_const_1 "Lean.Doc.Parser.roleFn._lam_1._closed_0._boxed_const_1" = { let x_1 = 123u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { pub c_l_private_lean_docstring_parser_0_lean_doc_parser_blockcommandfn_intro_lam_0_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.blockCommandFn.intro._lam_0._boxed_const_1" = {
        let x_1 = 125u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { pub c_l_private_lean_docstring_parser_0_lean_doc_parser_emphlike_lam_3_closed_1_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.emphLike._lam_3._closed_1._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { pub c_l_private_lean_docstring_parser_0_lean_doc_parser_rolefn_bracketed_closed_0_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._closed_0._boxed_const_1" = {
        let x_1 = 91u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { pub c_l_private_lean_docstring_parser_0_lean_doc_parser_rolefn_bracketed_lam_2_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.roleFn.bracketed._lam_2._boxed_const_1" = {
        let x_1 = 93u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { pub c_l_private_lean_docstring_parser_0_lean_doc_parser_skipblock_nonemptyline_closed_2_boxed_const_1 "_private.Lean.DocString.Parser.0.Lean.Doc.Parser.skipBlock.nonEmptyLine._closed_2._boxed_const_1" = {
        let x_1 = 10u32;
        boxed(x_1 as usize)
    } }
}
