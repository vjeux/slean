//! Port of Lake's `Lake.Toml.Grammar` (`src/lake/Lake/Toml/Grammar.lean`): the TOML v1.0.0
//! grammar's parser functions (whitespace, comments, strings, numerals and date-times) and the
//! parsers built from them, on Lean's parser state (slean-parser's `Lean.Parser.Types`). The
//! formatters and parenthesizers that `run_parser_attribute_hooks` generates are the original's.
//! Lake code is not under a heartbeat budget.
//!
//! The partial recursive parser functions are loops: each recursive call is a tail call on the
//! state, so the loop visits the same states in the same order.

#![forbid(unsafe_code)]

use super::parser_util::{
    at_end, ch_atom, ch_fn, digit_fn, digit_pair_fn, dynamic_node, get, lit, lit_with_antiquot,
    mk_lit, mk_unexpected_char_error, next, next_pos, sep_by_char1, sep_by_linebreak, str_fn, strs,
    take_while1, trailing, unexpected,
};
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, PosRaw, SourceInfo, SourceInfoApi};
use lean_types::lean::parser::types::{Parser, ParserContext, ParserState};
use lean_types::prelude::*;
use slean_lean::parser::safe::basic as b;
use slean_lean::parser::safe::types as t;

lean_obj::import! {
    /// `Lake.Toml.wsFn` as a `ParserFn`.
    pub pap fn ws_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_wsFn___boxed" / 2;
    /// `Lake.Toml.trailingFn` as a `ParserFn`.
    pub pap fn trailing_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_trailingFn___boxed" / 2;
    /// `Lake.Toml.skipFn` as a `ParserFn`.
    pub pap fn skip_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_skipFn___boxed" / 2;
    /// `Lake.Toml.unquotedKeyFn` as a `ParserFn`.
    pub pap fn unquoted_key_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_unquotedKeyFn___boxed" / 2;
    /// `Lake.Toml.basicStringFn` as a `ParserFn`.
    pub pap fn basic_string_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_basicStringFn" / 2;
    /// `Lake.Toml.literalStringFn` as a `ParserFn`.
    pub pap fn literal_string_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_literalStringFn___boxed" / 2;
    /// `Lake.Toml.mlBasicStringFn` as a `ParserFn`.
    pub pap fn ml_basic_string_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_mlBasicStringFn" / 2;
    /// `Lake.Toml.mlLiteralStringFn` as a `ParserFn`.
    pub pap fn ml_literal_string_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_mlLiteralStringFn" / 2;
    /// `Lake.Toml.numeralFn` as a `ParserFn`.
    pub pap fn numeral_fn_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_numeralFn" / 2;
    /// `(·.isOfKind kind)` of `numeralOfKind` (its compiled lambda).
    pub pap fn numeral_of_kind_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_numeralOfKind___lam__0___boxed" / 2;
    /// `valCore` as a `Parser → Parser`.
    pub pap fn val_core_pap() -> lean_obj::closure::Closure = "l___private_Lake_Toml_Grammar_0__Lake_Toml_valCore" / 1;
}

// The grammar's parsers (the module's globals).
lean_obj::global! {
    pub static TRAILING_WS: lean_types::lean::parser::types::Parser = "l_Lake_Toml_trailingWs";
    pub static TRAILING_SEP: lean_types::lean::parser::types::Parser = "l_Lake_Toml_trailingSep";
    pub static UNQUOTED_KEY: lean_types::lean::parser::types::Parser = "l_Lake_Toml_unquotedKey";
    pub static BASIC_STRING: lean_types::lean::parser::types::Parser = "l_Lake_Toml_basicString";
    pub static LITERAL_STRING: lean_types::lean::parser::types::Parser = "l_Lake_Toml_literalString";
    pub static ML_BASIC_STRING: lean_types::lean::parser::types::Parser = "l_Lake_Toml_mlBasicString";
    pub static ML_LITERAL_STRING: lean_types::lean::parser::types::Parser = "l_Lake_Toml_mlLiteralString";
    pub static QUOTED_KEY: lean_types::lean::parser::types::Parser = "l_Lake_Toml_quotedKey";
    pub static SIMPLE_KEY: lean_types::lean::parser::types::Parser = "l_Lake_Toml_simpleKey";
    pub static KEY: lean_types::lean::parser::types::Parser = "l_Lake_Toml_key";
    pub static STD_TABLE: lean_types::lean::parser::types::Parser = "l_Lake_Toml_stdTable";
    pub static ARRAY_TABLE: lean_types::lean::parser::types::Parser = "l_Lake_Toml_arrayTable";
    pub static TABLE: lean_types::lean::parser::types::Parser = "l_Lake_Toml_table";
    pub static HEADER: lean_types::lean::parser::types::Parser = "l_Lake_Toml_header";
    pub static STRING: lean_types::lean::parser::types::Parser = "l_Lake_Toml_string";
    pub static TRUE: lean_types::lean::parser::types::Parser = "l_Lake_Toml_true";
    pub static FALSE: lean_types::lean::parser::types::Parser = "l_Lake_Toml_false";
    pub static BOOLEAN: lean_types::lean::parser::types::Parser = "l_Lake_Toml_boolean";
    pub static NUMERAL_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lake_Toml_numeralAntiquot";
    pub static NUMERAL: lean_types::lean::parser::types::Parser = "l_Lake_Toml_numeral";
    pub static VAL: lean_types::lean::parser::types::Parser = "l_Lake_Toml_val";
}

/// `Lake.Toml.<s>`.
fn kind(s: &str) -> Name {
    b::name(&["Lake", "Toml", s])
}

/// `[s!"'{c}'"]`, `chFn`'s default expectation.
fn quoted(c: char) -> List<LString> {
    strs(&[&format!("'{c}'")])
}

/// `p >> q` on states: `q` unless `p` failed.
fn then(s: ParserState, q: impl FnOnce(ParserState) -> ParserState) -> ParserState {
    if t::has_error(&s) { s } else { q(s) }
}

/// `pushLit kind startPos skipFn`: the input from `startPos` as a literal, no trailing input.
fn push_lit_skip(kind_name: &str, start: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let stop = t::state_pos(&s);
    let inp = t::input_of(c);
    let val = t::input_extract(inp, start, stop);
    let info = SourceInfo::original(
        t::mk_empty_substring_at(inp, start),
        t::pos(start),
        t::input_substring(inp, stop, stop),
        t::pos(stop),
    );
    t::push_syntax(s, mk_lit(kind(kind_name), val, info))
}

// ---------------------------------------------------------------------------------------------
// Trailing functions

/// `Lake.Toml.isControlChar c`: a TOML control character (tabs and spaces excluded).
#[lean_obj::lean_export("Lake.Toml.isControlChar", boxed)]
pub fn is_control_char(c: char) -> bool {
    c == '\x7F' || (c < '\x20' && c != '\t')
}

fn is_control_u32(c: u32) -> bool {
    c == 0x7F || (c < 0x20 && c != 0x09)
}

/// `Lake.Toml.wsFn`: optional horizontal whitespace.
#[lean_obj::lean_export("Lake.Toml.wsFn", boxed)]
pub fn ws_fn(c: &ParserContext, s: ParserState) -> ParserState {
    b::take_while_fn(b::CharPred::Rust(|c| c == 0x20 || c == 0x09), c, s)
}

/// `crlfAuxFn` (private): the LF of a CRLF newline.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.crlfAuxFn", boxed)]
pub fn crlf_aux_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let err_msg = "invalid newline; no LF after CR";
    let i = t::state_pos(&s);
    if at_end(c, i) {
        unexpected(s, err_msg, List::nil())
    } else if get(c, i) == '\n' {
        next(s, c, i)
    } else {
        unexpected(s, err_msg, List::nil())
    }
}

/// `Lake.Toml.newlineFn`: a newline.
#[lean_obj::lean_export("Lake.Toml.newlineFn", boxed)]
pub fn newline_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return t::mk_eoi_error(s, strs(&["newline"]));
    }
    let curr = get(c, i);
    if curr == '\n' {
        next(s, c, i)
    } else if curr == '\r' {
        crlf_aux_fn(c, next(s, c, i))
    } else {
        mk_unexpected_char_error(s, curr, strs(&["newline"]), true)
    }
}

/// `commentBodyFn` (private): the body of a comment.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.commentBodyFn", boxed)]
pub fn comment_body_fn(c: &ParserContext, s: ParserState) -> ParserState {
    b::take_until_fn(b::CharPred::Rust(is_control_u32), c, s)
}

/// `Lake.Toml.commentFn`: a line comment.
#[lean_obj::lean_export("Lake.Toml.commentFn", boxed)]
pub fn comment_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let s = ch_fn('#', strs(&["comment"]), c, s);
    then(s, |s| comment_body_fn(c, s))
}

/// `Lake.Toml.wsNewlineFn`: optional whitespace and newlines.
#[lean_obj::lean_export("Lake.Toml.wsNewlineFn", boxed)]
pub fn ws_newline_fn(c: &ParserContext, mut s: ParserState) -> ParserState {
    loop {
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return s;
        }
        let curr = get(c, i);
        if curr == ' ' || curr == '\t' || curr == '\n' {
            s = next(s, c, i);
        } else if curr == '\r' {
            s = crlf_aux_fn(c, next(s, c, i));
            if t::has_error(&s) {
                return s;
            }
        } else {
            return s;
        }
    }
}

/// `Lake.Toml.trailingFn`: optional whitespace, newlines and comments.
#[lean_obj::lean_export("Lake.Toml.trailingFn", boxed)]
pub fn trailing_fn(c: &ParserContext, mut s: ParserState) -> ParserState {
    loop {
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return s;
        }
        let curr = get(c, i);
        if curr == ' ' || curr == '\t' || curr == '\n' {
            s = next(s, c, i);
        } else if curr == '\r' {
            s = crlf_aux_fn(c, next(s, c, i));
            if t::has_error(&s) {
                return s;
            }
        } else if curr == '#' {
            s = comment_body_fn(c, next(s, c, i));
            if t::has_error(&s) {
                return s;
            }
        } else {
            return s;
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Strings

/// `Lake.Toml.isEscapeChar c`: a TOML character escape.
#[lean_obj::lean_export("Lake.Toml.isEscapeChar", boxed)]
pub fn is_escape_char(c: char) -> bool {
    matches!(c, 'b' | 't' | 'n' | 'f' | 'r' | '"' | '\\')
}

/// `repeatFn n hexDigitFn`.
fn hex_digits(n: usize, c: &ParserContext, mut s: ParserState) -> ParserState {
    for _ in 0..n {
        s = b::hex_digit_fn(c, s);
        if t::has_error(&s) {
            return s;
        }
    }
    s
}

/// `escapeSeqFn stringGap` (private): a TOML escape sequence after a `\`.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.escapeSeqFn", boxed)]
pub fn escape_seq_fn(string_gap: bool, c: ParserContext, s: ParserState) -> ParserState {
    escape_seq(string_gap, &c, s)
}

fn escape_seq(string_gap: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let expected = || strs(&["escape sequence"]);
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return t::mk_eoi_error(s, expected());
    }
    let curr = get(c, i);
    let if_string_gap = |s: ParserState, p: &dyn Fn(ParserState) -> ParserState| {
        if string_gap {
            p(next(s, c, i))
        } else {
            unexpected(s, "string gap is forbidden here", expected())
        }
    };
    if is_escape_char(curr) {
        next(s, c, i)
    } else if curr == 'u' {
        hex_digits(4, c, next(s, c, i))
    } else if curr == 'U' {
        hex_digits(8, c, next(s, c, i))
    } else if curr == ' ' || curr == '\t' {
        if_string_gap(s, &|s| {
            let s = ws_fn(c, s);
            let s = then(s, |s| newline_fn(c, s));
            then(s, |s| ws_newline_fn(c, s))
        })
    } else if curr == '\n' {
        if_string_gap(s, &|s| ws_newline_fn(c, s))
    } else if curr == '\r' {
        if_string_gap(s, &|s| then(crlf_aux_fn(c, s), |s| ws_newline_fn(c, s)))
    } else {
        unexpected(s, "invalid escape sequence", List::nil())
    }
}

/// `basicStringAuxFn startPos` (private): the rest of a basic string.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.basicStringAuxFn")]
pub fn basic_string_aux_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    basic_string_aux(t::pos_usize(&start_pos), &c, s)
}

fn basic_string_aux(start: usize, c: &ParserContext, mut s: ParserState) -> ParserState {
    loop {
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return t::mk_unexpected_error_at(s, "unterminated basic string", start);
        }
        let curr = get(c, i);
        if curr == '"' {
            return next(s, c, i);
        } else if curr == '\\' {
            s = escape_seq(false, c, next(s, c, i));
            if t::has_error(&s) {
                return s;
            }
        } else if is_control_char(curr) {
            return mk_unexpected_char_error(s, curr, List::nil(), true);
        } else {
            s = next(s, c, i);
        }
    }
}

/// `Lake.Toml.basicStringFn`: a basic string.
#[lean_obj::lean_export("Lake.Toml.basicStringFn")]
pub fn basic_string_fn(c: ParserContext, s: ParserState) -> ParserState {
    let start = t::state_pos(&s);
    let s = ch_fn('"', strs(&["basic string"]), &c, s);
    then(s, |s| basic_string_aux(start, &c, s))
}

/// `literalStringAuxFn startPos` (private): the rest of a literal string.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.literalStringAuxFn", boxed)]
pub fn literal_string_aux_fn(start_pos: PosRaw, c: &ParserContext, s: ParserState) -> ParserState {
    literal_string_aux(t::pos_usize(&start_pos), c, s)
}

fn literal_string_aux(start: usize, c: &ParserContext, mut s: ParserState) -> ParserState {
    loop {
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return t::mk_unexpected_error_at(s, "unterminated literal string", start);
        }
        let curr = get(c, i);
        if curr == '\'' {
            return next(s, c, i);
        } else if is_control_char(curr) {
            return mk_unexpected_char_error(s, curr, List::nil(), true);
        } else {
            s = next(s, c, i);
        }
    }
}

/// `Lake.Toml.literalStringFn`: a literal string.
#[lean_obj::lean_export("Lake.Toml.literalStringFn", boxed)]
pub fn literal_string_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let start = t::state_pos(&s);
    let s = ch_fn('\'', strs(&["literal string"]), c, s);
    then(s, |s| literal_string_aux(start, c, s))
}

/// The multi-line string loops of `mlLiteralStringAuxFn` (`basic = false`) and
/// `mlBasicStringAuxFn` (`true`).
fn ml_string_aux(
    basic: bool,
    start: usize,
    mut quote_depth: u64,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let (quote, what) = if basic {
        ('"', "unterminated multi-line basic string")
    } else {
        ('\'', "unterminated multi-line literal string")
    };
    loop {
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return if quote_depth >= 3 {
                s
            } else {
                t::mk_unexpected_error_at(s, what, start)
            };
        }
        let curr = get(c, i);
        if curr == quote {
            s = next(s, c, i);
            if quote_depth >= 5 {
                return unexpected(s, "too many quotes", List::nil());
            }
            quote_depth += 1;
        } else if quote_depth >= 3 {
            return s;
        } else if curr == '\n' {
            s = next(s, c, i);
            quote_depth = 0;
        } else if curr == '\r' {
            s = crlf_aux_fn(c, next(s, c, i));
            if t::has_error(&s) {
                return s;
            }
            quote_depth = 0;
        } else if basic && curr == '\\' {
            s = escape_seq(true, c, next(s, c, i));
            if t::has_error(&s) {
                return s;
            }
            quote_depth = 0;
        } else if is_control_char(curr) {
            return mk_unexpected_char_error(s, curr, List::nil(), true);
        } else {
            s = next(s, c, i);
            quote_depth = 0;
        }
    }
}

/// A quote depth (a count of quotes; past `u64`, as many as it takes).
fn depth(n: &Nat) -> u64 {
    n.to_u64().unwrap_or(u64::MAX)
}

/// `mlLiteralStringAuxFn startPos quoteDepth` (private): the rest of a multi-line literal string.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.mlLiteralStringAuxFn", boxed)]
pub fn ml_literal_string_aux_fn(
    start_pos: PosRaw,
    quote_depth: Nat,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    ml_string_aux(false, t::pos_usize(&start_pos), depth(&quote_depth), c, s)
}

/// `atomicFn (repeatFn 3 (chFn quote [what]))`: the opening quotes of a multi-line string.
fn three_quotes(quote: char, what: &str, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = t::state_pos(&s);
    let mut s = s;
    for _ in 0..3 {
        s = ch_fn(quote, strs(&[what]), c, s);
        if t::has_error(&s) {
            return t::set_pos(s, ini_pos);
        }
    }
    s
}

/// `Lake.Toml.mlLiteralStringFn`: a multi-line literal string.
#[lean_obj::lean_export("Lake.Toml.mlLiteralStringFn")]
pub fn ml_literal_string_fn(c: ParserContext, s: ParserState) -> ParserState {
    let start = t::state_pos(&s);
    let s = three_quotes('\'', "multi-line literal string", &c, s);
    then(s, |s| ml_string_aux(false, start, 0, &c, s))
}

/// `mlBasicStringAuxFn startPos quoteDepth` (private): the rest of a multi-line basic string.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.mlBasicStringAuxFn")]
pub fn ml_basic_string_aux_fn(
    start_pos: PosRaw,
    quote_depth: Nat,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    ml_string_aux(true, t::pos_usize(&start_pos), depth(&quote_depth), &c, s)
}

/// `Lake.Toml.mlBasicStringFn`: a multi-line basic string.
#[lean_obj::lean_export("Lake.Toml.mlBasicStringFn")]
pub fn ml_basic_string_fn(c: ParserContext, s: ParserState) -> ParserState {
    let start = t::state_pos(&s);
    let s = three_quotes('"', "multi-line basic string", &c, s);
    then(s, |s| ml_string_aux(true, start, 0, &c, s))
}

// ---------------------------------------------------------------------------------------------
// Numerals (date-times, floats and integers)

/// `hourMinFn` (private): `HH:MM`.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.hourMinFn", boxed)]
pub fn hour_min_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let s = digit_pair_fn(strs(&["hour digit"]), c, s);
    let s = then(s, |s| ch_fn(':', quoted(':'), c, s));
    then(s, |s| digit_pair_fn(strs(&["minute digit"]), c, s))
}

/// `timeTailFn allowOffset` (private): the fraction and offset of a time.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.timeTailFn", boxed)]
pub fn time_tail_fn(allow_offset: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return s;
    }
    let curr = get(c, i);
    if curr == '.' {
        let s = next(s, c, i);
        let s = take_while1(|x| (0x30..=0x39).contains(&x), strs(&["millisecond"]), c, s);
        if t::has_error(&s) {
            return s;
        }
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return s;
        }
        time_offset(allow_offset, get(c, i), next_pos(c, i), c, s)
    } else {
        time_offset(allow_offset, curr, next_pos(c, i), c, s)
    }
}

/// `timeTailFn.timeOffsetFn allowOffset curr nextPos` (private): a time offset.
#[lean_obj::lean_export(
    "_private.Lake.Toml.Grammar.0.Lake.Toml.timeTailFn.timeOffsetFn",
    boxed
)]
pub fn time_tail_fn_time_offset_fn(
    allow_offset: bool,
    curr: char,
    next_pos: PosRaw,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    time_offset(allow_offset, curr, t::pos_usize(&next_pos), c, s)
}

fn time_offset(
    allow_offset: bool,
    curr: char,
    next_pos: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if curr == 'Z' || curr == 'z' {
        if allow_offset {
            t::set_pos(s, next_pos)
        } else {
            unexpected(s, "time offset is forbidden here", List::nil())
        }
    } else if curr == '+' || curr == '-' {
        if allow_offset {
            hour_min_fn(c, t::set_pos(s, next_pos))
        } else {
            unexpected(s, "time offset is forbidden here", List::nil())
        }
    } else {
        s
    }
}

/// `timeAuxFn allowOffset` (private): `MM:SS` and the tail of a time.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.timeAuxFn", boxed)]
pub fn time_aux_fn(allow_offset: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let s = digit_pair_fn(strs(&["minute digit"]), c, s);
    let s = then(s, |s| ch_fn(':', quoted(':'), c, s));
    let s = then(s, |s| digit_pair_fn(strs(&["second digit"]), c, s));
    then(s, |s| time_tail_fn(allow_offset, c, s))
}

/// `Lake.Toml.timeFn allowOffset`: a time.
#[lean_obj::lean_export("Lake.Toml.timeFn", boxed)]
pub fn time_fn(allow_offset: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let s = digit_pair_fn(strs(&["hour"]), c, s);
    let s = then(s, |s| ch_fn(':', quoted(':'), c, s));
    then(s, |s| time_aux_fn(allow_offset, c, s))
}

/// `optTimeFn` (private): the optional time of a date-time.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.optTimeFn", boxed)]
pub fn opt_time_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return s;
    }
    let curr = get(c, i);
    if curr == 'T' || curr == 't' {
        time_fn(true, c, next(s, c, i))
    } else if curr == ' ' {
        let t_pos = next_pos(c, i);
        let s = time_fn(true, c, t::set_pos(s, t_pos));
        if t::has_error(&s) && t::state_pos(&s) == t_pos {
            let size = t::state_stack_size(&s).saturating_sub(1);
            t::restore(s, size, i)
        } else {
            s
        }
    } else {
        s
    }
}

/// `dateTimeAuxFn` (private): `MM-DD` and the optional time of a date-time.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.dateTimeAuxFn", boxed)]
pub fn date_time_aux_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let s = digit_pair_fn(strs(&["month digit"]), c, s);
    let s = then(s, |s| ch_fn('-', quoted('-'), c, s));
    let s = then(s, |s| digit_pair_fn(strs(&["day digit"]), c, s));
    then(s, |s| opt_time_fn(c, s))
}

/// `Lake.Toml.dateTimeFn`: a date-time.
#[lean_obj::lean_export("Lake.Toml.dateTimeFn", boxed)]
pub fn date_time_fn(c: &ParserContext, mut s: ParserState) -> ParserState {
    for _ in 0..4 {
        s = digit_fn(strs(&["year digit"]), c, s);
        if t::has_error(&s) {
            return s;
        }
    }
    let s = ch_fn('-', quoted('-'), c, s);
    then(s, |s| date_time_aux_fn(c, s))
}

fn is_digit(c: char) -> bool {
    c.is_ascii_digit()
}

/// `decExpFn` (private): a decimal exponent after the `e`.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decExpFn", boxed)]
pub fn dec_exp_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let expected = strs(&["decimal exponent"]);
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return t::mk_eoi_error(s, expected);
    }
    let curr = get(c, i);
    if curr == '-' || curr == '+' {
        sep_by_char1(&is_digit, '_', &expected, c, next(s, c, i), true)
    } else if curr.is_ascii_digit() {
        sep_by_char1(&is_digit, '_', &expected, c, next(s, c, i), false)
    } else {
        mk_unexpected_char_error(s, curr, expected, true)
    }
}

/// `optDecExpFn` (private): an optional decimal exponent.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.optDecExpFn", boxed)]
pub fn opt_dec_exp_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return s;
    }
    let curr = get(c, i);
    if curr == 'e' || curr == 'E' {
        dec_exp_fn(c, next(s, c, i))
    } else {
        s
    }
}

/// `decNumberTailAuxFn startPos curr nextPos` (private): the fraction or exponent of a decimal
/// number, then the literal.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decNumberTailAuxFn", boxed)]
pub fn dec_number_tail_aux_fn(
    start_pos: PosRaw,
    curr: char,
    next_pos: PosRaw,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    dec_number_tail_aux(
        t::pos_usize(&start_pos),
        curr,
        t::pos_usize(&next_pos),
        &c,
        s,
    )
}

fn dec_number_tail_aux(
    start: usize,
    curr: char,
    next_pos: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if curr == '.' {
        let s = t::set_pos(s, next_pos);
        let s = sep_by_char1(&is_digit, '_', &strs(&["decimal fraction"]), c, s, true);
        if t::has_error(&s) {
            return s;
        }
        let s = opt_dec_exp_fn(c, s);
        if t::has_error(&s) {
            return s;
        }
        push_lit_skip("float", start, c, s)
    } else if curr == 'e' || curr == 'E' {
        let s = t::set_pos(s, next_pos);
        let s = dec_exp_fn(c, s);
        if t::has_error(&s) {
            return s;
        }
        push_lit_skip("float", start, c, s)
    } else {
        push_lit_skip("decInt", start, c, s)
    }
}

/// `decNumberTailFn startPos` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decNumberTailFn")]
pub fn dec_number_tail_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    dec_number_tail(t::pos_usize(&start_pos), &c, s)
}

fn dec_number_tail(start: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let i = t::state_pos(&s);
    if at_end(c, i) {
        push_lit_skip("decInt", start, c, s)
    } else {
        dec_number_tail_aux(start, get(c, i), next_pos(c, i), c, s)
    }
}

/// Where the mutual `decNumberSepFn`/`decNumberAuxFn`/`decNumberFn` loop is.
enum DecNumber {
    /// `decNumberSepFn startPos curr nextPos`.
    Sep(char, usize),
    /// `decNumberAuxFn startPos`.
    Aux,
    /// `decNumberFn startPos`.
    Fn,
}

/// The mutual `decNumberSepFn`, `decNumberAuxFn` and `decNumberFn`, as one loop.
fn dec_number(
    start: usize,
    mut at: DecNumber,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    loop {
        match at {
            DecNumber::Sep(curr, next_pos) => {
                if curr == '_' {
                    s = t::set_pos(s, next_pos);
                    at = DecNumber::Fn;
                } else {
                    return dec_number_tail_aux(start, curr, next_pos, c, s);
                }
            }
            DecNumber::Aux => {
                let i = t::state_pos(&s);
                if at_end(c, i) {
                    return push_lit_skip("decInt", start, c, s);
                }
                let curr = get(c, i);
                if curr.is_ascii_digit() {
                    s = next(s, c, i);
                } else {
                    at = DecNumber::Sep(curr, next_pos(c, i));
                }
            }
            DecNumber::Fn => {
                let i = t::state_pos(&s);
                let expected = || strs(&["decimal integer", "float"]);
                if at_end(c, i) {
                    return t::mk_eoi_error(s, expected());
                }
                let curr = get(c, i);
                if curr.is_ascii_digit() {
                    s = next(s, c, i);
                    at = DecNumber::Aux;
                } else {
                    return mk_unexpected_char_error(s, curr, expected(), true);
                }
            }
        }
    }
}

/// `decNumberSepFn startPos curr nextPos` (private): after the digits of a decimal number.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decNumberSepFn", boxed)]
pub fn dec_number_sep_fn(
    start_pos: PosRaw,
    curr: char,
    next_pos: PosRaw,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let at = DecNumber::Sep(curr, t::pos_usize(&next_pos));
    dec_number(t::pos_usize(&start_pos), at, &c, s)
}

/// `decNumberAuxFn startPos` (private): the digits of a decimal number.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decNumberAuxFn")]
pub fn dec_number_aux_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    dec_number(t::pos_usize(&start_pos), DecNumber::Aux, &c, s)
}

/// `decNumberFn startPos` (private): a digit, then a decimal number.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decNumberFn")]
pub fn dec_number_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    dec_number(t::pos_usize(&start_pos), DecNumber::Fn, &c, s)
}

/// `strFn str [expected] >> pushLit `Lake.Toml.float startPos`.
fn special_float(
    str: &str,
    expected: &str,
    start: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = str_fn(LString::new(str), strs(&[expected]), c.clone(), s);
    then(s, |s| push_lit_skip("float", start, c, s))
}

/// `infAuxFn startPos` (private): the rest of `inf`.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.infAuxFn")]
pub fn inf_aux_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    special_float("nf", "'inf'", t::pos_usize(&start_pos), &c, s)
}

/// `nanAuxFn startPos` (private): the rest of `nan`.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.nanAuxFn")]
pub fn nan_aux_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    special_float("an", "'nan'", t::pos_usize(&start_pos), &c, s)
}

/// `decimalFn startPos` (private): a decimal number or a special float after a sign.
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decimalFn")]
pub fn decimal_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    decimal(t::pos_usize(&start_pos), &c, s)
}

fn decimal(start: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let expected = || strs(&["decimal integer", "float"]);
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return t::mk_eoi_error(s, expected());
    }
    let curr = get(c, i);
    if curr == '0' {
        dec_number_tail(start, c, next(s, c, i))
    } else if curr.is_ascii_digit() {
        dec_number(start, DecNumber::Aux, c, next(s, c, i))
    } else if curr == 'i' {
        special_float("nf", "'inf'", start, c, next(s, c, i))
    } else if curr == 'n' {
        special_float("an", "'nan'", start, c, next(s, c, i))
    } else {
        mk_unexpected_char_error(s, curr, expected(), true)
    }
}

/// `decNumeralAuxFn startPos` (private): after a leading non-zero digit: an integer, a float, a
/// time (`HH:`) or a date-time (`YYYY-`).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.decNumeralAuxFn")]
pub fn dec_numeral_aux_fn(start_pos: PosRaw, c: ParserContext, s: ParserState) -> ParserState {
    dec_numeral_aux(t::pos_usize(&start_pos), &c, s)
}

fn dec_numeral_aux(start: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let i = t::state_pos(&s);
    if at_end(c, i) {
        return t::mk_eoi_error(s, strs(&["decimal integer", "float", "date-time"]));
    }
    // `NN`
    let curr = get(c, i);
    let np = next_pos(c, i);
    if !curr.is_ascii_digit() {
        return dec_number(start, DecNumber::Sep(curr, np), c, s);
    }
    let s = t::set_pos(s, np);
    let i = np;
    if at_end(c, i) {
        return push_lit_skip("decInt", start, c, s);
    }
    let curr = get(c, i);
    let np = next_pos(c, i);
    if curr == ':' {
        // `HH:`
        let s = t::set_pos(s, np);
        let s = time_aux_fn(false, c, s);
        return then(s, |s| push_lit_skip("dateTime", start, c, s));
    }
    if !curr.is_ascii_digit() {
        return dec_number(start, DecNumber::Sep(curr, np), c, s);
    }
    // `NNN`
    let s = t::set_pos(s, np);
    let i = np;
    if at_end(c, i) {
        return push_lit_skip("decInt", start, c, s);
    }
    let curr = get(c, i);
    let np = next_pos(c, i);
    if !curr.is_ascii_digit() {
        return dec_number(start, DecNumber::Sep(curr, np), c, s);
    }
    // `NNNN`
    let s = t::set_pos(s, np);
    let i = np;
    if at_end(c, i) {
        return push_lit_skip("decInt", start, c, s);
    }
    let curr = get(c, i);
    let np = next_pos(c, i);
    if curr == '-' {
        // `YYYY-`
        let s = t::set_pos(s, np);
        let s = date_time_aux_fn(c, s);
        then(s, |s| push_lit_skip("dateTime", start, c, s))
    } else if curr.is_ascii_digit() {
        let s = t::set_pos(s, np);
        dec_number(start, DecNumber::Aux, c, s)
    } else {
        dec_number(start, DecNumber::Sep(curr, np), c, s)
    }
}

/// `sepByChar1Fn p '_' [expected]`, then a literal of `kind` on success.
fn radix_int(
    p: fn(char) -> bool,
    expected: &str,
    kind_name: &str,
    start: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = sep_by_char1(&p, '_', &strs(&[expected]), c, s, true);
    then(s, |s| push_lit_skip(kind_name, start, c, s))
}

/// The body of `numeralFn`, which `atomicFn` runs.
fn numeral_body(c: &ParserContext, s: ParserState) -> ParserState {
    use super::parser_util::{is_bin_digit, is_hex_digit, is_oct_digit};
    let start = t::state_pos(&s);
    let expected = || strs(&["integer", "float", "date-time"]);
    if at_end(c, start) {
        return t::mk_eoi_error(s, expected());
    }
    let curr = get(c, start);
    if curr == '0' {
        let s = next(s, c, start);
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return push_lit_skip("decInt", start, c, s);
        }
        let curr = get(c, i);
        if curr == 'b' {
            radix_int(
                is_bin_digit,
                "binary integer",
                "binNum",
                start,
                c,
                next(s, c, i),
            )
        } else if curr == 'o' {
            radix_int(
                is_oct_digit,
                "octal integer",
                "octNum",
                start,
                c,
                next(s, c, i),
            )
        } else if curr == 'x' {
            radix_int(
                is_hex_digit,
                "hexadecimal integer",
                "hexNum",
                start,
                c,
                next(s, c, i),
            )
        } else if curr.is_ascii_digit() {
            let s = next(s, c, i);
            let s = ch_fn(':', quoted(':'), c, s);
            let s = then(s, |s| time_aux_fn(false, c, s));
            then(s, |s| push_lit_skip("dateTime", start, c, s))
        } else {
            dec_number_tail_aux(start, curr, next_pos(c, i), c, s)
        }
    } else if curr.is_ascii_digit() {
        dec_numeral_aux(start, c, next(s, c, start))
    } else if curr == '+' || curr == '-' {
        decimal(start, c, next(s, c, start))
    } else if curr == 'i' {
        special_float("nf", "'inf'", start, c, next(s, c, start))
    } else if curr == 'n' {
        special_float("an", "'nan'", start, c, next(s, c, start))
    } else {
        unexpected(s, &format!("unexpected '{curr}'"), expected())
    }
}

/// `Lake.Toml.numeralFn`: a numeral (an integer, a float or a date-time), atomically.
#[lean_obj::lean_export("Lake.Toml.numeralFn")]
pub fn numeral_fn(c: ParserContext, s: ParserState) -> ParserState {
    let ini_pos = t::state_pos(&s);
    let s = numeral_body(&c, s);
    if t::has_error(&s) {
        t::set_pos(s, ini_pos)
    } else {
        s
    }
}

// ---------------------------------------------------------------------------------------------
// Parsers

/// `Lake.Toml.trailingWs`: `trailing wsFn`.
#[lean_obj::lean_export("Lake.Toml.trailingWs", module = "Lake.Toml.Grammar")]
pub fn trailing_ws() -> Parser {
    trailing(ws_fn_pap().into_obj())
}

/// `Lake.Toml.trailingSep`: `trailing trailingFn`.
#[lean_obj::lean_export("Lake.Toml.trailingSep", module = "Lake.Toml.Grammar")]
pub fn trailing_sep() -> Parser {
    trailing(trailing_fn_pap().into_obj())
}

/// `Lake.Toml.unquotedKeyFn`: an unquoted key.
#[lean_obj::lean_export("Lake.Toml.unquotedKeyFn", boxed)]
pub fn unquoted_key_fn(c: &ParserContext, s: ParserState) -> ParserState {
    take_while1(
        |x| char::from_u32(x).is_some_and(|x| x.is_ascii_alphanumeric() || x == '_' || x == '-'),
        strs(&["unquoted key"]),
        c,
        s,
    )
}

/// `litWithAntiquot name `Lake.Toml.<name> p`.
fn toml_lit(name: &str, p: Closure, trailing_fn: Closure) -> Parser {
    lit_with_antiquot(
        LString::new(name),
        kind(name),
        p.into_obj(),
        trailing_fn.into_obj(),
        false,
    )
}

/// `Lake.Toml.unquotedKey`.
#[lean_obj::lean_export("Lake.Toml.unquotedKey", module = "Lake.Toml.Grammar")]
pub fn unquoted_key() -> Parser {
    toml_lit("unquotedKey", unquoted_key_fn_pap(), skip_fn_pap())
}

/// `Lake.Toml.basicString`.
#[lean_obj::lean_export("Lake.Toml.basicString", module = "Lake.Toml.Grammar")]
pub fn basic_string() -> Parser {
    toml_lit("basicString", basic_string_fn_pap(), skip_fn_pap())
}

/// `Lake.Toml.literalString`.
#[lean_obj::lean_export("Lake.Toml.literalString", module = "Lake.Toml.Grammar")]
pub fn literal_string() -> Parser {
    toml_lit("literalString", literal_string_fn_pap(), skip_fn_pap())
}

/// `Lake.Toml.mlBasicString`.
#[lean_obj::lean_export("Lake.Toml.mlBasicString", module = "Lake.Toml.Grammar")]
pub fn ml_basic_string() -> Parser {
    toml_lit("mlBasicString", ml_basic_string_fn_pap(), skip_fn_pap())
}

/// `Lake.Toml.mlLiteralString`.
#[lean_obj::lean_export("Lake.Toml.mlLiteralString", module = "Lake.Toml.Grammar")]
pub fn ml_literal_string() -> Parser {
    toml_lit("mlLiteralString", ml_literal_string_fn_pap(), skip_fn_pap())
}

/// `Lake.Toml.quotedKey`: `basicString <|> literalString`.
#[lean_obj::lean_export("Lake.Toml.quotedKey", module = "Lake.Toml.Grammar")]
pub fn quoted_key() -> Parser {
    slean_lean::parser::safe::entries::orelse(
        BASIC_STRING.get().clone(),
        LITERAL_STRING.get().clone(),
    )
}

/// `nodeWithAntiquot name `Lake.Toml.<name> p anonymous`.
fn toml_node(name: &str, p: Parser, anonymous: bool) -> Parser {
    slean_lean::parser::safe::entries::node_with_antiquot(
        LString::new(name),
        kind(name),
        p,
        anonymous,
    )
}

/// `p₁ >> p₂ >> … >> pₙ`, associating to the right as Lean's `>>` does for `Parser`.
fn seq(ps: Vec<Parser>) -> Parser {
    let mut it = ps.into_iter().rev();
    let last = it.next().expect("a sequence of parsers is not empty");
    it.fold(last, |q, p| {
        slean_lean::parser::safe::entries::andthen(p, q)
    })
}

/// `Lake.Toml.simpleKey`.
#[lean_obj::lean_export("Lake.Toml.simpleKey", module = "Lake.Toml.Grammar")]
pub fn simple_key() -> Parser {
    toml_node(
        "simpleKey",
        slean_lean::parser::safe::entries::orelse(
            UNQUOTED_KEY.get().clone(),
            QUOTED_KEY.get().clone(),
        ),
        true,
    )
}

/// `chAtom c [s!"'{c}'"]`.
fn ch_atom_default(c: char) -> Parser {
    ch_atom(c, quoted(c), skip_fn_pap().into_obj())
}

/// `Lake.Toml.key`.
#[lean_obj::lean_export("Lake.Toml.key", module = "Lake.Toml.Grammar")]
pub fn key() -> Parser {
    let sep = seq(vec![
        TRAILING_WS.get().clone(),
        ch_atom_default('.'),
        TRAILING_WS.get().clone(),
    ]);
    toml_node(
        "key",
        slean_lean::parser::safe::entries::set_expected(
            strs(&["key"]),
            slean_lean::parser::safe::entries::sep_by1(
                SIMPLE_KEY.get().clone(),
                LString::new("."),
                sep,
                false,
            ),
        ),
        true,
    )
}

/// `Lake.Toml.stdTable`.
#[lean_obj::lean_export("Lake.Toml.stdTable", module = "Lake.Toml.Grammar")]
pub fn std_table() -> Parser {
    let open =
        slean_lean::parser::safe::entries::atomic(slean_lean::parser::safe::entries::andthen(
            ch_atom('[', strs(&["table"]), skip_fn_pap().into_obj()),
            slean_lean::parser::safe::entries::not_followed_by(
                ch_atom_default('['),
                LString::new("'['"),
            ),
        ));
    toml_node(
        "stdTable",
        seq(vec![
            open,
            TRAILING_WS.get().clone(),
            KEY.get().clone(),
            TRAILING_WS.get().clone(),
            ch_atom_default(']'),
        ]),
        false,
    )
}

/// `Lake.Toml.arrayTable`.
#[lean_obj::lean_export("Lake.Toml.arrayTable", module = "Lake.Toml.Grammar")]
pub fn array_table() -> Parser {
    let open =
        slean_lean::parser::safe::entries::atomic(slean_lean::parser::safe::entries::andthen(
            ch_atom('[', strs(&["table"]), skip_fn_pap().into_obj()),
            ch_atom_default('['),
        ));
    toml_node(
        "arrayTable",
        seq(vec![
            open,
            TRAILING_WS.get().clone(),
            KEY.get().clone(),
            TRAILING_WS.get().clone(),
            ch_atom_default(']'),
            ch_atom_default(']'),
        ]),
        false,
    )
}

/// `Lake.Toml.table`: `stdTable <|> arrayTable`.
#[lean_obj::lean_export("Lake.Toml.table", module = "Lake.Toml.Grammar")]
pub fn table() -> Parser {
    slean_lean::parser::safe::entries::orelse(STD_TABLE.get().clone(), ARRAY_TABLE.get().clone())
}

/// `keyvalCore val` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.keyvalCore")]
pub fn keyval_core(val: Parser) -> Parser {
    toml_node(
        "keyval",
        seq(vec![
            KEY.get().clone(),
            TRAILING_WS.get().clone(),
            ch_atom_default('='),
            TRAILING_WS.get().clone(),
            val,
        ]),
        true,
    )
}

/// `expressionCore val` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.expressionCore")]
pub fn expression_core(val: Parser) -> Parser {
    slean_lean::parser::safe::entries::with_antiquot(
        slean_lean::parser::safe::entries::mk_antiquot(
            LString::new("expression"),
            kind("expression"),
            true,
            true,
        ),
        slean_lean::parser::safe::entries::orelse(keyval_core(val), TABLE.get().clone()),
    )
}

/// `Lake.Toml.header`.
#[lean_obj::lean_export("Lake.Toml.header", module = "Lake.Toml.Grammar")]
pub fn header() -> Parser {
    toml_lit("header", skip_fn_pap(), trailing_fn_pap())
}

/// `tomlCore val` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.tomlCore")]
pub fn toml_core(val: Parser) -> Parser {
    let line = slean_lean::parser::safe::entries::andthen(
        expression_core(val),
        TRAILING_SEP.get().clone(),
    );
    toml_node(
        "toml",
        slean_lean::parser::safe::entries::andthen(
            HEADER.get().clone(),
            sep_by_linebreak(line, true),
        ),
        true,
    )
}

/// `inlineTableCore val` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.inlineTableCore")]
pub fn inline_table_core(val: Parser) -> Parser {
    let open = ch_atom('{', strs(&["inline-table"]), trailing_fn_pap().into_obj());
    let item =
        slean_lean::parser::safe::entries::andthen(keyval_core(val), TRAILING_WS.get().clone());
    let comma = ch_atom(',', quoted(','), ws_fn_pap().into_obj());
    toml_node(
        "inlineTable",
        seq(vec![
            open,
            slean_lean::parser::safe::entries::sep_by(item, LString::new(","), comma, false),
            ch_atom_default('}'),
        ]),
        false,
    )
}

/// `arrayCore val` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.arrayCore")]
pub fn array_core(val: Parser) -> Parser {
    let open = ch_atom('[', strs(&["array"]), trailing_fn_pap().into_obj());
    let item = slean_lean::parser::safe::entries::andthen(val, TRAILING_SEP.get().clone());
    let comma = ch_atom(',', quoted(','), trailing_fn_pap().into_obj());
    toml_node(
        "array",
        seq(vec![
            open,
            slean_lean::parser::safe::entries::sep_by(item, LString::new(","), comma, true),
            ch_atom_default(']'),
        ]),
        false,
    )
}

/// `Lake.Toml.string`.
#[lean_obj::lean_export("Lake.Toml.string", module = "Lake.Toml.Grammar")]
pub fn string() -> Parser {
    let alts = slean_lean::parser::safe::entries::orelse(
        ML_BASIC_STRING.get().clone(),
        slean_lean::parser::safe::entries::orelse(
            BASIC_STRING.get().clone(),
            slean_lean::parser::safe::entries::orelse(
                ML_LITERAL_STRING.get().clone(),
                LITERAL_STRING.get().clone(),
            ),
        ),
    );
    toml_node(
        "string",
        slean_lean::parser::safe::entries::set_expected(strs(&["string"]), alts),
        false,
    )
}

/// `lit `Lake.Toml.<name> (strFn name)`.
fn keyword(name: &str) -> Parser {
    let p = super::parser_util::str_fn_pap(
        LString::new(name).into_obj(),
        strs(&[&format!("'{name}'")]).into_obj(),
    );
    lit(kind(name), p.into_obj(), skip_fn_pap().into_obj())
}

/// `Lake.Toml.true`.
#[lean_obj::lean_export("Lake.Toml.true", module = "Lake.Toml.Grammar")]
pub fn true_() -> Parser {
    keyword("true")
}

/// `Lake.Toml.false`.
#[lean_obj::lean_export("Lake.Toml.false", module = "Lake.Toml.Grammar")]
pub fn false_() -> Parser {
    keyword("false")
}

/// `Lake.Toml.boolean`.
#[lean_obj::lean_export("Lake.Toml.boolean", module = "Lake.Toml.Grammar")]
pub fn boolean() -> Parser {
    toml_node(
        "boolean",
        slean_lean::parser::safe::entries::orelse(TRUE.get().clone(), FALSE.get().clone()),
        false,
    )
}

/// `Lake.Toml.numeralAntiquot`.
#[lean_obj::lean_export("Lake.Toml.numeralAntiquot", module = "Lake.Toml.Grammar")]
pub fn numeral_antiquot() -> Parser {
    let anti = |name: &str| {
        slean_lean::parser::safe::entries::mk_antiquot(LString::new(name), kind(name), false, false)
    };
    let pseudo = slean_lean::parser::safe::entries::mk_antiquot(
        LString::new("numeral"),
        kind("numeral"),
        true,
        true,
    );
    ["float", "decInt", "binNum", "octNum", "hexNum", "dateTime"]
        .iter()
        .rev()
        .fold(pseudo, |q, name| {
            slean_lean::parser::safe::entries::orelse(anti(name), q)
        })
}

/// `Lake.Toml.numeral`: a value starting with a numeral (a date-time, a float or an integer).
#[lean_obj::lean_export("Lake.Toml.numeral", module = "Lake.Toml.Grammar")]
pub fn numeral() -> Parser {
    slean_lean::parser::safe::entries::with_antiquot(
        NUMERAL_ANTIQUOT.get().clone(),
        dynamic_node(numeral_fn_pap().into_obj()),
    )
}

/// `Lake.Toml.numeralOfKind name kind`: a numeral of the kind.
#[lean_obj::lean_export("Lake.Toml.numeralOfKind")]
pub fn numeral_of_kind(name: LString, kind: Name) -> Parser {
    let check = slean_lean::parser::safe::entries::check_stack_top(
        numeral_of_kind_lam_0_pap(kind.into_obj()).into_obj(),
        LString::new("illegal numeral kind"),
    );
    slean_lean::parser::safe::entries::andthen(
        NUMERAL.get().clone(),
        slean_lean::parser::safe::entries::set_expected(List::from_vec(vec![name]), check),
    )
}

/// `Lake.Toml.float`.
#[lean_obj::lean_export("Lake.Toml.float", module = "Lake.Toml.Grammar")]
pub fn float() -> Parser {
    numeral_of_kind(LString::new("float"), kind("float"))
}

/// `Lake.Toml.decInt`.
#[lean_obj::lean_export("Lake.Toml.decInt", module = "Lake.Toml.Grammar")]
pub fn dec_int() -> Parser {
    numeral_of_kind(LString::new("decimal integer"), kind("decInt"))
}

/// `Lake.Toml.binNum`.
#[lean_obj::lean_export("Lake.Toml.binNum", module = "Lake.Toml.Grammar")]
pub fn bin_num() -> Parser {
    numeral_of_kind(LString::new("binary number"), kind("binNum"))
}

/// `Lake.Toml.octNum`.
#[lean_obj::lean_export("Lake.Toml.octNum", module = "Lake.Toml.Grammar")]
pub fn oct_num() -> Parser {
    numeral_of_kind(LString::new("octal number"), kind("octNum"))
}

/// `Lake.Toml.hexNum`.
#[lean_obj::lean_export("Lake.Toml.hexNum", module = "Lake.Toml.Grammar")]
pub fn hex_num() -> Parser {
    numeral_of_kind(LString::new("hexadecimal number"), kind("hexNum"))
}

/// `Lake.Toml.dateTime`.
#[lean_obj::lean_export("Lake.Toml.dateTime", module = "Lake.Toml.Grammar")]
pub fn date_time() -> Parser {
    numeral_of_kind(LString::new("date-time"), kind("dateTime"))
}

/// `valCore val` (private).
#[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.valCore")]
pub fn val_core(val: Parser) -> Parser {
    slean_lean::parser::safe::entries::orelse(
        STRING.get().clone(),
        slean_lean::parser::safe::entries::orelse(
            BOOLEAN.get().clone(),
            slean_lean::parser::safe::entries::orelse(
                NUMERAL.get().clone(),
                slean_lean::parser::safe::entries::orelse(
                    array_core(val.clone()),
                    inline_table_core(val),
                ),
            ),
        ),
    )
}

/// `Lake.Toml.val`.
#[lean_obj::lean_export("Lake.Toml.val", module = "Lake.Toml.Grammar")]
pub fn val() -> Parser {
    super::parser_util::rec_node_with_antiquot(
        LString::new("val"),
        kind("val"),
        val_core_pap().into_obj(),
        true,
    )
}

/// `Lake.Toml.array`.
#[lean_obj::lean_export("Lake.Toml.array", module = "Lake.Toml.Grammar")]
pub fn array() -> Parser {
    array_core(VAL.get().clone())
}

/// `Lake.Toml.inlineTable`.
#[lean_obj::lean_export("Lake.Toml.inlineTable", module = "Lake.Toml.Grammar")]
pub fn inline_table() -> Parser {
    inline_table_core(VAL.get().clone())
}

/// `Lake.Toml.keyval`.
#[lean_obj::lean_export("Lake.Toml.keyval", module = "Lake.Toml.Grammar")]
pub fn keyval() -> Parser {
    keyval_core(VAL.get().clone())
}

/// `Lake.Toml.expression`.
#[lean_obj::lean_export("Lake.Toml.expression", module = "Lake.Toml.Grammar")]
pub fn expression() -> Parser {
    expression_core(VAL.get().clone())
}

/// `Lake.Toml.toml`.
#[lean_obj::lean_export("Lake.Toml.toml", module = "Lake.Toml.Grammar")]
pub fn toml() -> Parser {
    slean_lean::parser::safe::entries::with_cache(kind("toml"), toml_core(VAL.get().clone()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toml_character_classes_are_lakes() {
        assert!(is_control_char('\x7f') && is_control_char('\x01') && !is_control_char('\t'));
        assert!(!is_control_char(' ') && !is_control_char('a'));
        assert!(is_escape_char('"') && is_escape_char('\\') && !is_escape_char('u'));
    }
}

/// `Lake.Toml.numeralOfKind._lam_0 kind stx`: `stx.isOfKind kind` (the stack check).
#[lean_obj::lean_export("Lake.Toml.numeralOfKind._lam_0", boxed)]
pub fn numeral_of_kind_lam_0(kind: &lean_obj::Obj, stx: lean_obj::Obj) -> u8 {
    use lean_obj::Value as _;
    slean_init::core_data::init::prelude::syntax_is_of_kind(
        lean_types::init::prelude::Syntax::from_obj(stx),
        lean_types::init::prelude::Name::cast_ref(kind),
    ) as u8
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.Toml.key.formatter._closed_0._boxed_const_1", module = "Lake.Toml.Grammar")] pub c_l_lake_toml_key_formatter_closed_0_boxed_const_1 "Lake.Toml.key.formatter._closed_0._boxed_const_1" = { let x_1 = 46u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.Toml.stdTable.formatter._closed_0._boxed_const_1", module = "Lake.Toml.Grammar")] pub c_l_lake_toml_stdtable_formatter_closed_0_boxed_const_1 "Lake.Toml.stdTable.formatter._closed_0._boxed_const_1" = { let x_1 = 91u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.Toml.stdTable.formatter._closed_5._boxed_const_1", module = "Lake.Toml.Grammar")] pub c_l_lake_toml_stdtable_formatter_closed_5_boxed_const_1 "Lake.Toml.stdTable.formatter._closed_5._boxed_const_1" = { let x_1 = 93u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Toml.Grammar.0.Lake.Toml.keyvalCore.formatter._closed_0._boxed_const_1", module = "Lake.Toml.Grammar")] pub c_l_private_lake_toml_grammar_0_lake_toml_keyvalcore_formatter_closed_0_boxed_const_1 "_private.Lake.Toml.Grammar.0.Lake.Toml.keyvalCore.formatter._closed_0._boxed_const_1" = {
        let x_1 = 61u32;
        boxed(x_1 as usize)
    } }
}
