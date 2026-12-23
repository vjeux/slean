//! Port of Lake's `Lake.Toml.ParserUtil` (`src/lake/Lake/Toml/ParserUtil.lean`): the parser
//! functions and combinators Lake's TOML grammar is built from, on Lean's parser state
//! (slean-parser's port of `Lean.Parser.Types`). The scoped `AndThen ParserFn` instance, used only
//! by elaboration (its uses are inlined), and the formatters and parenthesizers that
//! `run_parser_attribute_hooks` generates are the original's. Lake code is not under a heartbeat
//! budget.
//!
//! A `ParserFn` is a closure of the parser context and state; the `Parser` builders make the
//! closures compiled Lean makes (`import!`'s `pap` form over the exported symbols).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoApi, SourceInfoView, SubstringRawApi, Syntax, SyntaxApi,
    SyntaxView,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::parser::types::{
    CacheableParserContextApi, InputContext, Parser, ParserContext, ParserState, ParserStateApi,
};
use lean_types::monad::{FormatterM, ParenthesizerM};
use lean_types::prelude::*;
use slean_lean::parser::safe::basic as b;
use slean_lean::parser::safe::types as t;

lean_obj::import! {
    /// `atomFn p trailingFn` as a `ParserFn`.
    pub pap fn atom_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_atomFn" / 4;
    /// `chFn c expected` as a `ParserFn`.
    pub pap fn ch_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_chFn___boxed" / 4;
    /// `strFn s expected` as a `ParserFn`.
    pub pap fn str_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_strFn" / 4;
    /// `litFn kind p trailingFn` as a `ParserFn`.
    pub pap fn lit_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_litFn" / 5;
    /// `extendTrailingFn p` as a `ParserFn`.
    pub pap fn extend_trailing_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_extendTrailingFn" / 3;
    /// `recNodeFn f` as a `ParserFn`.
    pub pap fn rec_node_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lake_Toml_ParserUtil_0__Lake_Toml_recNodeFn" / 3;
    /// `recNodeWithAntiquot.go name kind f anonymous` as a `Parser → Parser`.
    pub pap fn rec_node_with_antiquot_go_pap(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lake_Toml_ParserUtil_0__Lake_Toml_recNodeWithAntiquot_go___boxed" / 5;
    /// `skipInsideQuotFn p` as a `ParserFn`.
    pub pap fn skip_inside_quot_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_skipInsideQuotFn" / 3;
}

type FResult<T> = Result<T, Exception>;

/// A character of the input (`Char` is a scalar value; an invalid position reads `'A'`).
pub(crate) fn ch(c: u32) -> char {
    char::from_u32(c).unwrap_or('A')
}

/// A Lean `Char → Bool` closure applied to a character.
pub(crate) fn lean_pred(p: &Closure, c: char) -> bool {
    p.apply1(Obj::boxed(c as usize)).unbox() != Some(0)
}

/// The input context of a parser context.
pub(crate) fn input(c: &ParserContext) -> &InputContext {
    t::input_of(c)
}

/// `c.atEnd i`.
pub(crate) fn at_end(c: &ParserContext, i: usize) -> bool {
    t::input_at_end(input(c), i)
}

/// `c.get' i h`.
pub(crate) fn get(c: &ParserContext, i: usize) -> char {
    ch(t::input_get(input(c), i))
}

/// `c.next' i h`.
pub(crate) fn next_pos(c: &ParserContext, i: usize) -> usize {
    t::input_next(input(c), i)
}

/// `s.next' c i h`.
pub(crate) fn next(s: ParserState, c: &ParserContext, i: usize) -> ParserState {
    t::next(s, input(c), i)
}

/// A list of strings.
pub(crate) fn strs(items: &[&str]) -> List<LString> {
    b::list_of(items)
}

/// `s.mkUnexpectedError msg expected`.
pub(crate) fn unexpected(s: ParserState, msg: &str, expected: List<LString>) -> ParserState {
    t::mk_unexpected_error(s, LString::new(msg), expected, true)
}

/// `p c s` for a `ParserFn` closure object.
pub(crate) fn run_fn(p: &Obj, c: &ParserContext, s: ParserState) -> ParserState {
    t::run(&Closure::from_obj(p.clone()), c, s)
}

/// `Lake.Toml.isBinDigit c`.
#[lean_obj::lean_export("Lake.Toml.isBinDigit", boxed)]
pub fn is_bin_digit(c: char) -> bool {
    c == '0' || c == '1'
}

/// `Lake.Toml.isOctDigit c`.
#[lean_obj::lean_export("Lake.Toml.isOctDigit", boxed)]
pub fn is_oct_digit(c: char) -> bool {
    ('0'..='7').contains(&c)
}

/// `Lake.Toml.isHexDigit c`.
#[lean_obj::lean_export("Lake.Toml.isHexDigit", boxed)]
pub fn is_hex_digit(c: char) -> bool {
    c.is_ascii_hexdigit()
}

/// `Lake.Toml.skipFn`: the state unchanged.
#[lean_obj::lean_export("Lake.Toml.skipFn", boxed)]
pub fn skip_fn(_c: &ParserContext, s: &ParserState) -> ParserState {
    s.clone()
}

/// `Lake.Toml.skipFn._redArg s`: the state unchanged.
#[lean_obj::lean_export("Lake.Toml.skipFn._redArg", boxed)]
pub fn skip_fn_red_arg(s: &Obj) -> Obj {
    s.clone()
}

/// `Lake.Toml.usePosFn f`: `f` of the current position.
#[lean_obj::lean_export("Lake.Toml.usePosFn")]
pub fn use_pos_fn(f: Obj, c: ParserContext, s: ParserState) -> ParserState {
    let pos = s.pos().clone();
    ParserState::from_obj(Closure::from_obj(f).into_apply3(
        pos.into_obj(),
        c.into_obj(),
        s.into_obj(),
    ))
}

/// `Lake.Toml.optFn p`: `p`, or nothing when it fails without consuming input.
#[lean_obj::lean_export("Lake.Toml.optFn")]
pub fn opt_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    let ini_sz = t::state_stack_size(&s);
    let ini_pos = t::state_pos(&s);
    let s = run_fn(&p, &c, s);
    if t::has_error(&s) && t::state_pos(&s) == ini_pos {
        t::restore(s, ini_sz, ini_pos)
    } else {
        s
    }
}

/// `Lake.Toml.repeatFn n p`: `n` repetitions of `p`.
#[lean_obj::lean_export("Lake.Toml.repeatFn")]
pub fn repeat_fn(n: Nat, p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    repeat_fn_loop(p, c, n, s)
}

/// `repeatFn.loop`: the remaining `n` repetitions, stopping at the first error.
#[lean_obj::lean_export("_private.Lake.Toml.ParserUtil.0.Lake.Toml.repeatFn.loop")]
pub fn repeat_fn_loop(p: Obj, c: ParserContext, n: Nat, mut s: ParserState) -> ParserState {
    let p = Closure::from_obj(p);
    // A count past `u64` repeats until the first error, as the original would in practice.
    let mut n = n.to_u64().unwrap_or(u64::MAX);
    while n > 0 {
        s = t::run(&p, &c, s);
        if t::has_error(&s) {
            return s;
        }
        n -= 1;
    }
    s
}

/// `Lake.Toml.mkUnexpectedCharError s c expected pushMissing`.
#[lean_obj::lean_export("Lake.Toml.mkUnexpectedCharError", boxed)]
pub fn mk_unexpected_char_error(
    s: ParserState,
    c: char,
    expected: List<LString>,
    push_missing: bool,
) -> ParserState {
    t::mk_unexpected_error(
        s,
        LString::new(&format!("unexpected '{c}'")),
        expected,
        push_missing,
    )
}

/// `satisfyFn` over a Rust predicate.
pub(crate) fn satisfy(
    p: impl Fn(char) -> bool,
    expected: List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let i = t::state_pos(&s);
    if at_end(c, i) {
        t::mk_eoi_error(s, expected)
    } else {
        let curr = get(c, i);
        if p(curr) {
            next(s, c, i)
        } else {
            mk_unexpected_char_error(s, curr, expected, true)
        }
    }
}

/// `Lake.Toml.satisfyFn p expected`: one character satisfying `p`.
#[lean_obj::lean_export("Lake.Toml.satisfyFn", boxed)]
pub fn satisfy_fn(
    p: Obj,
    expected: List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let p = Closure::from_obj(p);
    satisfy(|x| lean_pred(&p, x), expected, c, s)
}

/// `takeWhile1Fn` over a Rust predicate.
pub(crate) fn take_while1(
    p: fn(u32) -> bool,
    expected: List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = satisfy(|x| p(x as u32), expected, c, s);
    if t::has_error(&s) {
        s
    } else {
        b::take_while_fn(b::CharPred::Rust(p), c, s)
    }
}

/// `Lake.Toml.takeWhile1Fn p expected`: one or more characters satisfying `p`.
#[lean_obj::lean_export("Lake.Toml.takeWhile1Fn", boxed)]
pub fn take_while1_fn(
    p: Obj,
    expected: List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let p = Closure::from_obj(p);
    let s = satisfy(|x| lean_pred(&p, x), expected, c, s);
    if t::has_error(&s) {
        s
    } else {
        b::take_while_fn(b::CharPred::Lean(&p), c, s)
    }
}

/// `Lake.Toml.digitFn expected`: one decimal digit.
#[lean_obj::lean_export("Lake.Toml.digitFn", boxed)]
pub fn digit_fn(expected: List<LString>, c: &ParserContext, s: ParserState) -> ParserState {
    satisfy(|x| x.is_ascii_digit(), expected, c, s)
}

/// `Lake.Toml.digitPairFn expected`: two decimal digits.
#[lean_obj::lean_export("Lake.Toml.digitPairFn", boxed)]
pub fn digit_pair_fn(expected: List<LString>, c: &ParserContext, s: ParserState) -> ParserState {
    let s = digit_fn(expected.clone(), c, s);
    if t::has_error(&s) {
        s
    } else {
        digit_fn(expected, c, s)
    }
}

/// `Lake.Toml.chFn c expected`: the character `c`.
#[lean_obj::lean_export("Lake.Toml.chFn", boxed)]
pub fn ch_fn(ch: char, expected: List<LString>, c: &ParserContext, s: ParserState) -> ParserState {
    satisfy(|d| d == ch, expected, c, s)
}

/// The character of `str` at byte `p` (`String.Pos.Raw.get'`).
fn str_get(str: &LString, p: usize) -> char {
    ch(slean_rt::string::utf8_get(str, &Nat::small(p)))
}

/// `Lake.Toml.strAuxFn str expected strPos`: the characters of `str` from `strPos` on.
#[lean_obj::lean_export("Lake.Toml.strAuxFn", boxed)]
pub fn str_aux_fn(
    str: &LString,
    expected: List<LString>,
    str_pos: PosRaw,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    str_aux(str, &expected, t::pos_usize(&str_pos), c, s)
}

fn str_aux(
    str: &LString,
    expected: &List<LString>,
    mut p: usize,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let size = str.as_bytes().len();
    while p < size {
        let curr = str_get(str, p);
        s = ch_fn(curr, expected.clone(), c, s);
        if t::has_error(&s) {
            return s;
        }
        p += curr.len_utf8();
    }
    s
}

/// `Lake.Toml.strFn str expected`: `str`, atomically (`atomicFn`).
#[lean_obj::lean_export("Lake.Toml.strFn")]
pub fn str_fn(
    str: LString,
    expected: List<LString>,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = t::state_pos(&s);
    let s = str_aux(&str, &expected, 0, &c, s);
    if t::has_error(&s) {
        t::set_pos(s, ini_pos)
    } else {
        s
    }
}

/// `sepByChar1AuxFn` (`after_sep = false`) and `sepByChar1Fn` (`true`) over a predicate, as one
/// loop: characters satisfying `p` separated by single `sep`s.
pub(crate) fn sep_by_char1(
    p: &dyn Fn(char) -> bool,
    sep: char,
    expected: &List<LString>,
    c: &ParserContext,
    mut s: ParserState,
    mut after_sep: bool,
) -> ParserState {
    loop {
        let i = t::state_pos(&s);
        if at_end(c, i) {
            return s;
        }
        let curr = get(c, i);
        if after_sep {
            s = next(s, c, i);
            if p(curr) {
                after_sep = false;
            } else if curr == sep {
                return unexpected(
                    s,
                    &format!("unexpected separator '{curr}'"),
                    expected.clone(),
                );
            } else {
                return mk_unexpected_char_error(s, curr, expected.clone(), true);
            }
        } else if p(curr) {
            s = next(s, c, i);
        } else if curr == sep {
            s = next(s, c, i);
            after_sep = true;
        } else {
            return s;
        }
    }
}

/// `Lake.Toml.sepByChar1AuxFn p sep expected`: after a character satisfying `p`.
#[lean_obj::lean_export("Lake.Toml.sepByChar1AuxFn", boxed)]
pub fn sep_by_char1_aux_fn(
    p: Obj,
    sep: char,
    expected: List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let p = Closure::from_obj(p);
    sep_by_char1(&|x| lean_pred(&p, x), sep, &expected, c, s, false)
}

/// `Lake.Toml.sepByChar1Fn p sep expected`: one or more characters satisfying `p`, separated by
/// single `sep`s.
#[lean_obj::lean_export("Lake.Toml.sepByChar1Fn", boxed)]
pub fn sep_by_char1_fn(
    p: Obj,
    sep: char,
    expected: List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let p = Closure::from_obj(p);
    sep_by_char1(&|x| lean_pred(&p, x), sep, &expected, c, s, true)
}

/// `SourceInfo.original leading pos trailing endPos` of byte positions.
fn original(
    c: &ParserContext,
    start: usize,
    stop: usize,
    ws_stop: usize,
    end: usize,
) -> SourceInfo {
    let inp = input(c);
    SourceInfo::original(
        t::mk_empty_substring_at(inp, start),
        t::pos(start),
        t::input_substring(inp, stop, ws_stop),
        t::pos(end),
    )
}

/// `Lake.Toml.pushAtom startPos trailingFn`: the input from `startPos` as an atom, with the
/// trailing input `trailingFn` consumes.
#[lean_obj::lean_export("Lake.Toml.pushAtom")]
pub fn push_atom(
    start_pos: PosRaw,
    trailing_fn: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let start = t::pos_usize(&start_pos);
    let stop = t::state_pos(&s);
    let val = t::input_extract(input(&c), start, stop);
    let s = run_fn(&trailing_fn, &c, s);
    let ws_stop = t::state_pos(&s);
    let end = start + val.as_bytes().len();
    let info = original(&c, start, stop, ws_stop, end);
    t::push_syntax(s, Syntax::atom(info, val))
}

/// `Lake.Toml.atomFn p trailingFn`: what `p` consumes as an atom.
#[lean_obj::lean_export("Lake.Toml.atomFn")]
pub fn atom_fn(p: Obj, trailing_fn: Obj, c: ParserContext, s: ParserState) -> ParserState {
    let start_pos = s.pos().clone();
    let s = run_fn(&p, &c, s);
    if t::has_error(&s) {
        s
    } else {
        push_atom(start_pos, trailing_fn, c, s)
    }
}

/// `Lake.Toml.atom p trailingFn`.
#[lean_obj::lean_export("Lake.Toml.atom")]
pub fn atom(p: Obj, trailing_fn: Obj) -> Parser {
    b::parser_of(atom_fn_pap(p, trailing_fn))
}

fn msg_text(s: &str) -> lean_types::lean::message::MessageData {
    slean_lean::core::rt::message::of_format(lean_types::init::data::format::basic::Format::text(
        LString::new(s),
    ))
}

/// `Lake.Toml.atom.formatter`: the current atom as a token, else a backtrack.
#[lean_obj::lean_export("Lake.Toml.atom.formatter", boxed, red_arg(x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn atom_formatter(m: &mut FormatterM<'_>, _p: &Obj, _trailing_fn: &Obj) -> FResult<Obj> {
    use lean_types::lean::message::MessageDataApi;
    let stx = slean_lean::pp::formatter::get_cur(m);
    let (info, val) = match stx.view() {
        SyntaxView::Atom { info, val } => (info.clone(), val.clone()),
        _ => {
            let cls = b::name(&["PrettyPrinter", "format", "backtrack"]);
            slean_lean::core::rt::trace::trace(m.inner_mut(), &cls, || {
                let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    stx.clone(),
                    lean_types::Option::none(),
                    false,
                );
                let m1 = lean_types::lean::message::MessageData::compose(
                    msg_text("unexpected syntax '"),
                    slean_lean::core::rt::message::of_format(f),
                );
                lean_types::lean::message::MessageData::compose(m1, msg_text("', expected atom"))
            })?;
            return slean_lean::pp::formatter::throw_backtrack();
        }
    };
    let pos = slean_lean::pp::formatter::get_expr_pos(&stx);
    slean_lean::pp::formatter::with_maybe_tag_with(m, pos, |m| {
        slean_lean::pp::formatter::push_token(m, info, val, false)
    })?;
    slean_lean::pp::formatter::go_left(m);
    Ok(Obj::boxed(0))
}

/// `atom.parenthesizer` (private): `visitToken`.
#[lean_obj::lean_export("_private.Lake.Toml.ParserUtil.0.Lake.Toml.atom.parenthesizer", boxed, red_arg(x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn atom_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    _p: &Obj,
    _trailing_fn: &Obj,
) -> FResult<Obj> {
    slean_lean::pp::parenthesizer::visit_token(m)
}

/// `Lake.Toml.chAtom c expected trailingFn`: the character `c` as an atom.
#[lean_obj::lean_export("Lake.Toml.chAtom", boxed)]
pub fn ch_atom(c: char, expected: List<LString>, trailing_fn: Obj) -> Parser {
    atom(
        ch_fn_pap(Obj::boxed(c as usize), expected.into_obj()).into_obj(),
        trailing_fn,
    )
}

/// `Lake.Toml.chAtom.formatter c`: `rawCh.formatter c`.
#[lean_obj::lean_export("Lake.Toml.chAtom.formatter", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn ch_atom_formatter(
    m: &mut FormatterM<'_>,
    c: char,
    _expected: &List<LString>,
    _trailing_fn: &Obj,
) -> FResult<Obj> {
    slean_lean::pp::formatter::raw_ch_formatter(m, c, false)
}

/// `Lake.Toml.chAtom.parenthesizer`: `visitToken`.
#[lean_obj::lean_export("Lake.Toml.chAtom.parenthesizer", boxed, types(ret = "()"))]
pub fn ch_atom_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    _c: char,
    _expected: &List<LString>,
    _trailing_fn: &Obj,
) -> FResult<Obj> {
    slean_lean::pp::parenthesizer::visit_token(m)
}

/// `Lake.Toml.strAtom s expected trailingFn`: the trimmed `s` as an atom.
#[lean_obj::lean_export("Lake.Toml.strAtom")]
pub fn str_atom(s: LString, expected: List<LString>, trailing_fn: Obj) -> Parser {
    let trimmed = LString::new(slean_base::chars::trim_ascii(s.as_str()));
    atom(
        str_fn_pap(trimmed.into_obj(), expected.into_obj()).into_obj(),
        trailing_fn,
    )
}

/// `Lake.Toml.strAtom.formatter s`: `symbolNoAntiquot.formatter s`.
#[lean_obj::lean_export("Lake.Toml.strAtom.formatter", boxed, types(ret = "()"))]
pub fn str_atom_formatter(
    m: &mut FormatterM<'_>,
    s: LString,
    _expected: &List<LString>,
    _trailing_fn: &Obj,
) -> FResult<Obj> {
    slean_lean::pp::formatter::symbol_no_antiquot_formatter(m, s)
}

/// `Lake.Toml.strAtom.parenthesizer`: `visitToken`.
#[lean_obj::lean_export("Lake.Toml.strAtom.parenthesizer", boxed, types(ret = "()"))]
pub fn str_atom_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    _s: &LString,
    _expected: &List<LString>,
    _trailing_fn: &Obj,
) -> FResult<Obj> {
    slean_lean::pp::parenthesizer::visit_token(m)
}

/// `Lake.Toml.pushLit kind startPos trailingFn`: the input from `startPos` as a literal of `kind`,
/// with the trailing input `trailingFn` consumes.
#[lean_obj::lean_export("Lake.Toml.pushLit")]
pub fn push_lit(
    kind: Name,
    start_pos: PosRaw,
    trailing_fn: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let start = t::pos_usize(&start_pos);
    let stop = t::state_pos(&s);
    let val = t::input_extract(input(&c), start, stop);
    let s = run_fn(&trailing_fn, &c, s);
    let ws_stop = t::state_pos(&s);
    let info = original(&c, start, stop, ws_stop, stop);
    t::push_syntax(s, mk_lit(kind, val, info))
}

/// `Syntax.mkLit kind val info`: a node of `kind` over the atom.
pub(crate) fn mk_lit(kind: Name, val: LString, info: SourceInfo) -> Syntax {
    let atom = Syntax::atom(info, val);
    Syntax::node(SourceInfo::none(), kind, LArray::from_vec(vec![atom]))
}

/// `Lake.Toml.litFn kind p trailingFn`: what `p` consumes as a literal of `kind`.
#[lean_obj::lean_export("Lake.Toml.litFn")]
pub fn lit_fn(
    kind: Name,
    p: Obj,
    trailing_fn: Obj,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = s.pos().clone();
    let s = run_fn(&p, &c, s);
    if t::has_error(&s) {
        s
    } else {
        push_lit(kind, ini_pos, trailing_fn, c, s)
    }
}

/// `Lake.Toml.lit kind p trailingFn`.
#[lean_obj::lean_export("Lake.Toml.lit")]
pub fn lit(kind: Name, p: Obj, trailing_fn: Obj) -> Parser {
    b::parser_of(lit_fn_pap(kind.into_obj(), p, trailing_fn))
}

/// `Lake.Toml.lit.formatter kind`: `visitAtom kind`.
#[lean_obj::lean_export("Lake.Toml.lit.formatter", boxed, types(ret = "()"))]
pub fn lit_formatter(
    m: &mut FormatterM<'_>,
    kind: Name,
    _p: &Obj,
    _trailing_fn: &Obj,
) -> FResult<Obj> {
    slean_lean::pp::formatter::visit_atom(m, kind)
}

/// `Lake.Toml.lit.parenthesizer`: `visitToken`.
#[lean_obj::lean_export("Lake.Toml.lit.parenthesizer", boxed, types(ret = "()"))]
pub fn lit_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    _kind: &Name,
    _p: &Obj,
    _trailing_fn: &Obj,
) -> FResult<Obj> {
    slean_lean::pp::parenthesizer::visit_token(m)
}

/// `Lake.Toml.litWithAntiquot name kind p trailingFn anonymous`.
#[lean_obj::lean_export("Lake.Toml.litWithAntiquot", boxed)]
pub fn lit_with_antiquot(
    name: LString,
    kind: Name,
    p: Obj,
    trailing_fn: Obj,
    anonymous: bool,
) -> Parser {
    slean_lean::parser::safe::entries::with_antiquot(
        slean_lean::parser::safe::entries::mk_antiquot(name, kind.clone(), anonymous, false),
        lit(kind, p, trailing_fn),
    )
}

/// `Lake.Toml.epsilon fn`: `fn` with `epsilonInfo`.
#[lean_obj::lean_export("Lake.Toml.epsilon")]
pub fn epsilon(f: Obj) -> Parser {
    b::mk_parser(b::epsilon_info(), Closure::from_obj(f))
}

/// `Lake.Toml.epsilon.formatter`: nothing.
#[lean_obj::lean_export(
    "Lake.Toml.epsilon.formatter",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(ret = "()")
)]
pub fn epsilon_formatter(_m: &mut FormatterM<'_>, _f: &Obj) -> FResult<Obj> {
    Ok(Obj::boxed(0))
}

/// `Lake.Toml.epsilon.parenthesizer`: nothing.
#[lean_obj::lean_export(
    "Lake.Toml.epsilon.parenthesizer",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(ret = "()")
)]
pub fn epsilon_parenthesizer(_m: &mut ParenthesizerM<'_>, _f: &Obj) -> FResult<Obj> {
    Ok(Obj::boxed(0))
}

/// `modifyTailInfo f stx` (private): `f` applied to the info of the syntax's last token.
#[lean_obj::lean_export("_private.Lake.Toml.ParserUtil.0.Lake.Toml.modifyTailInfo")]
pub fn modify_tail_info(f: Obj, stx: Syntax) -> Syntax {
    let f = Closure::from_obj(f);
    modify_tail(
        &|info: &SourceInfo| SourceInfo::from_obj(f.clone().into_apply1(info.clone().into_obj())),
        stx,
    )
}

fn modify_tail(f: &dyn Fn(&SourceInfo) -> SourceInfo, stx: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Atom { info, val } => Syntax::atom(f(info), val.clone()),
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => Syntax::ident(f(info), raw_val.clone(), val.clone(), preresolved.clone()),
        SyntaxView::Node { info, kind, args } => {
            let (info, kind, mut args) = (info.clone(), kind.clone(), args.clone());
            // `args.modify (args.size - 1)`: nothing for no arguments.
            if let Some(last) = args.len().checked_sub(1) {
                let mut a = args.make_mut();
                let tail = a.take(last);
                a.set(last, modify_tail(f, tail));
            }
            Syntax::node(info, kind, args)
        }
        _ => stx,
    }
}

/// `Lake.Toml.extendTrailingFn p`: `p`, then the trailing input of its last token extended to the
/// position it stopped at.
#[lean_obj::lean_export("Lake.Toml.extendTrailingFn")]
pub fn extend_trailing_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    let s = run_fn(&p, &c, s);
    let stop_pos = s.pos().clone();
    let tail = t::stack_back(s.stx_stack());
    let s = t::pop_syntax(s);
    let tail = modify_tail(
        &|info: &SourceInfo| match info.view() {
            SourceInfoView::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => SourceInfo::original(
                leading.clone(),
                pos.clone(),
                trailing.clone().with_stop_pos(stop_pos.clone()),
                end_pos.clone(),
            ),
            _ => info.clone(),
        },
        tail,
    );
    t::push_syntax(s, tail)
}

/// `Lake.Toml.trailing p`: `p` extending the trailing input of the previous token.
#[lean_obj::lean_export("Lake.Toml.trailing")]
pub fn trailing(p: Obj) -> Parser {
    epsilon(extend_trailing_fn_pap(p).into_obj())
}

/// `Lake.Toml.dynamicNode p`: `p` with the default info.
#[lean_obj::lean_export("Lake.Toml.dynamicNode")]
pub fn dynamic_node(p: Obj) -> Parser {
    b::parser_of(Closure::from_obj(p))
}

/// `Lake.Toml.dynamicNode.formatter`: the formatter of the current syntax's kind.
#[lean_obj::lean_export("Lake.Toml.dynamicNode.formatter", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn dynamic_node_formatter(m: &mut FormatterM<'_>, _p: &Obj) -> FResult<Obj> {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(
        slean_lean::pp::formatter::get_cur(m),
    );
    slean_lean::pp::for_kind::entries::formatter_for_kind_unsafe(m, kind)
        .map(|()| lean_obj::Obj::boxed(0))
}

/// `Lake.Toml.dynamicNode.parenthesizer`: the parenthesizer of the current syntax's kind.
#[lean_obj::lean_export("Lake.Toml.dynamicNode.parenthesizer", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn dynamic_node_parenthesizer(m: &mut ParenthesizerM<'_>, _p: &Obj) -> FResult<Obj> {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(
        slean_lean::pp::parenthesizer::get_cur(m),
    );
    slean_lean::pp::for_kind::entries::parenthesizer_for_kind_unsafe(m, kind)
        .map(|()| lean_obj::Obj::boxed(0))
}

/// `recNodeFn f` (private): `f` applied to the recursive node, run.
#[lean_obj::lean_export("_private.Lake.Toml.ParserUtil.0.Lake.Toml.recNodeFn")]
pub fn rec_node_fn(f: Obj, c: ParserContext, s: ParserState) -> ParserState {
    let inner = dynamic_node(rec_node_fn_pap(f.clone()).into_obj());
    let p = Parser::from_obj(Closure::from_obj(f).into_apply1(inner.into_obj()));
    t::run(&b::pfn(&p), &c, s)
}

/// `Lake.Toml.recNode f`: the fixed point of `f`.
#[lean_obj::lean_export("Lake.Toml.recNode")]
pub fn rec_node(f: Obj) -> Parser {
    dynamic_node(rec_node_fn_pap(f).into_obj())
}

/// `withCache kind $ withAntiquot (mkAntiquot name kind anonymous true) p`.
fn cached_with_antiquot(name: LString, kind: Name, anonymous: bool, p: Parser) -> Parser {
    slean_lean::parser::safe::entries::with_cache(
        kind.clone(),
        slean_lean::parser::safe::entries::with_antiquot(
            slean_lean::parser::safe::entries::mk_antiquot(name, kind, anonymous, true),
            p,
        ),
    )
}

/// `Lake.Toml.recNodeWithAntiquot name kind f anonymous`.
#[lean_obj::lean_export("Lake.Toml.recNodeWithAntiquot", boxed)]
pub fn rec_node_with_antiquot(name: LString, kind: Name, f: Obj, anonymous: bool) -> Parser {
    let go = rec_node_with_antiquot_go_pap(
        name.clone().into_obj(),
        kind.clone().into_obj(),
        f,
        Obj::boxed(usize::from(anonymous)),
    );
    cached_with_antiquot(name, kind, anonymous, rec_node(go.into_obj()))
}

/// `recNodeWithAntiquot.go name kind f anonymous p` (private).
#[lean_obj::lean_export(
    "_private.Lake.Toml.ParserUtil.0.Lake.Toml.recNodeWithAntiquot.go",
    boxed
)]
pub fn rec_node_with_antiquot_go(
    name: LString,
    kind: Name,
    f: Obj,
    anonymous: bool,
    p: Parser,
) -> Parser {
    let fp = Parser::from_obj(Closure::from_obj(f).into_apply1(p.into_obj()));
    cached_with_antiquot(name, kind, anonymous, fp)
}

/// `withAntiquotSpliceAndSuffix `sepBy p (symbol "*")`.
fn sep_by_splice(p: Parser) -> Parser {
    slean_lean::parser::safe::entries::with_antiquot_splice_and_suffix(
        b::name(&["sepBy"]),
        p,
        slean_lean::parser::safe::entries::symbol(LString::new("*")),
    )
}

/// `checkLinebreakBefore >> pushNone`.
fn linebreak_sep() -> Parser {
    slean_lean::parser::safe::entries::andthen(
        slean_lean::parser::safe::entries::check_linebreak_before(LString::new("line break")),
        slean_lean::lean_globals::lean::parser::basic::PUSH_NONE
            .get()
            .clone(),
    )
}

/// `Lake.Toml.sepByLinebreak p allowTrailingLinebreak`: `p`s separated by line breaks.
#[lean_obj::lean_export("Lake.Toml.sepByLinebreak", boxed)]
pub fn sep_by_linebreak(p: Parser, allow_trailing_linebreak: bool) -> Parser {
    slean_lean::parser::safe::entries::sep_by_no_antiquot(
        sep_by_splice(p),
        linebreak_sep(),
        allow_trailing_linebreak,
    )
}

/// `Lake.Toml.sepBy1Linebreak p allowTrailingLinebreak`: one or more `p`s separated by line
/// breaks.
#[lean_obj::lean_export("Lake.Toml.sepBy1Linebreak", boxed)]
pub fn sep_by1_linebreak(p: Parser, allow_trailing_linebreak: bool) -> Parser {
    slean_lean::parser::safe::entries::sep_by1_no_antiquot(
        sep_by_splice(p),
        linebreak_sep(),
        allow_trailing_linebreak,
    )
}

lean_obj::import! {
    /// `withAntiquotSpliceAndSuffix.formatter kind p suffix` as a `Formatter`.
    pap fn with_antiquot_splice_and_suffix_formatter_pap(kind: Obj, p: Obj, suffix: Obj) -> Closure = "l_Lean_Parser_withAntiquotSpliceAndSuffix_formatter___boxed" / 8;
    /// `symbol.formatter sym` as a `Formatter`.
    pap fn symbol_formatter_pap(sym: Obj) -> Closure = "l_Lean_Parser_symbol_formatter___boxed" / 6;
    /// `andthen.formatter p1 p2` as a `Formatter`.
    pap fn andthen_formatter_pap(p1: Obj, p2: Obj) -> Closure = "l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed" / 7;
    /// `checkLinebreakBefore.formatter` as a `Formatter`.
    pap fn check_linebreak_before_formatter_pap() -> Closure = "l_Lean_PrettyPrinter_Formatter_checkLinebreakBefore_formatter___boxed" / 5;
    /// `pushNone.formatter` (`goLeft`) as a `Formatter`.
    pap fn push_none_formatter_pap() -> Closure = "l_Lean_PrettyPrinter_Formatter_pushNone_formatter___boxed" / 5;
    /// `withAntiquotSpliceAndSuffix.parenthesizer kind p suffix` as a `Parenthesizer`.
    pap fn with_antiquot_splice_and_suffix_parenthesizer_pap(kind: Obj, p: Obj, suffix: Obj) -> Closure = "l_Lean_Parser_withAntiquotSpliceAndSuffix_parenthesizer___boxed" / 8;
    /// `symbol.parenthesizer sym` as a `Parenthesizer`.
    pap fn symbol_parenthesizer_pap(sym: Obj) -> Closure = "l_Lean_Parser_symbol_parenthesizer___boxed" / 6;
    /// `andthen.parenthesizer p1 p2` as a `Parenthesizer`.
    pap fn andthen_parenthesizer_pap(p1: Obj, p2: Obj) -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed" / 7;
    /// `checkLinebreakBefore.parenthesizer` as a `Parenthesizer`.
    pap fn check_linebreak_before_parenthesizer_pap() -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_checkLinebreakBefore_parenthesizer___boxed" / 5;
    /// `pushNone.parenthesizer` (`goLeft`) as a `Parenthesizer`.
    pap fn push_none_parenthesizer_pap() -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_pushNone_parenthesizer___boxed" / 5;
}

/// `Lake.Toml.sepByLinebreak.formatter p allowTrailingLinebreak`: `sepByNoAntiquot.formatter`
/// of the item (`withAntiquotSpliceAndSuffix `sepBy p (symbol "*")`) and the separator
/// (`checkLinebreakBefore >> pushNone`), as `sepByLinebreak` builds its parser.
#[lean_obj::lean_export("Lake.Toml.sepByLinebreak.formatter", boxed, types(ret = "()"))]
pub fn sep_by_linebreak_formatter(
    m: &mut FormatterM<'_>,
    p: Obj,
    _allow_trailing_linebreak: bool,
) -> FResult<Obj> {
    sep_by_linebreak_formatter_red_arg(m, p)
}

/// `Lake.Toml.sepByLinebreak.formatter._redArg p`.
#[lean_obj::lean_export(
    "Lake.Toml.sepByLinebreak.formatter._redArg",
    via = "Lean.PrettyPrinter.FormatterM",
    boxed
)]
pub fn sep_by_linebreak_formatter_red_arg(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    let item = with_antiquot_splice_and_suffix_formatter_pap(
        b::name(&["sepBy"]).into_obj(),
        p,
        symbol_formatter_pap(LString::new("*").into_obj()).into_obj(),
    );
    let sep = andthen_formatter_pap(
        check_linebreak_before_formatter_pap().into_obj(),
        push_none_formatter_pap().into_obj(),
    );
    slean_lean::pp::formatter::sep_by_no_antiquot_formatter(m, item.into_obj(), sep.into_obj())
}

/// `Lake.Toml.sepByLinebreak.parenthesizer p allowTrailingLinebreak`: as the formatter.
#[lean_obj::lean_export("Lake.Toml.sepByLinebreak.parenthesizer", boxed, types(ret = "()"))]
pub fn sep_by_linebreak_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    p: Obj,
    _allow_trailing_linebreak: bool,
) -> FResult<Obj> {
    sep_by_linebreak_parenthesizer_red_arg(m, p)
}

/// `Lake.Toml.sepByLinebreak.parenthesizer._redArg p`.
#[lean_obj::lean_export(
    "Lake.Toml.sepByLinebreak.parenthesizer._redArg",
    via = "Lean.PrettyPrinter.ParenthesizerM",
    boxed
)]
pub fn sep_by_linebreak_parenthesizer_red_arg(m: &mut ParenthesizerM<'_>, p: Obj) -> FResult<Obj> {
    let item = with_antiquot_splice_and_suffix_parenthesizer_pap(
        b::name(&["sepBy"]).into_obj(),
        p,
        symbol_parenthesizer_pap(LString::new("*").into_obj()).into_obj(),
    );
    let sep = andthen_parenthesizer_pap(
        check_linebreak_before_parenthesizer_pap().into_obj(),
        push_none_parenthesizer_pap().into_obj(),
    );
    slean_lean::pp::parenthesizer::sep_by_no_antiquot_parenthesizer(
        m,
        item.into_obj(),
        sep.into_obj(),
    )
}

/// `Lake.Toml.skipInsideQuotFn p`: `p`, except inside a quotation.
#[lean_obj::lean_export("Lake.Toml.skipInsideQuotFn")]
pub fn skip_inside_quot_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
    if !t::cacheable_of(&c).quot_depth().is_zero() {
        s
    } else {
        run_fn(&p, &c, s)
    }
}

/// `Lake.Toml.skipInsideQuot p`.
#[lean_obj::lean_export("Lake.Toml.skipInsideQuot")]
pub fn skip_inside_quot(p: Parser) -> Parser {
    b::with_fn(|f| skip_inside_quot_fn_pap(f.into_obj()), p)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toml_digit_classes_are_lakes() {
        assert!(is_bin_digit('1') && !is_bin_digit('2'));
        assert!(is_oct_digit('7') && !is_oct_digit('8'));
        assert!(is_hex_digit('F') && is_hex_digit('a') && !is_hex_digit('g'));
    }
}

// ----- The `_redArg` forms the compiled code calls (the formatters' and parenthesizers' unused
// arguments dropped), on untyped objects; each returns the `EStateM` result object.

lean_obj::import! {
    /// `Lean.PrettyPrinter.Parenthesizer.visitToken._redArg`
    fn parenthesizer_visit_token_red_arg(st: &Obj) -> Obj = "l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg";
    /// `Lean.PrettyPrinter.Formatter.visitAtom`
    fn formatter_visit_atom(kind: Obj, ctx: &Obj, st_ref: &Obj, core_ctx: &Obj, core_st: &Obj) -> Obj = "l_Lean_PrettyPrinter_Formatter_visitAtom";
    /// `Lean.PrettyPrinter.Formatter.symbolNoAntiquot.formatter`
    fn formatter_symbol_no_antiquot(sym: Obj, ctx: &Obj, st_ref: &Obj, core_ctx: &Obj, core_st: &Obj) -> Obj = "l_Lean_PrettyPrinter_Formatter_symbolNoAntiquot_formatter";
}

/// `Lake.Toml.chAtom.parenthesizer._redArg`: `visitToken`.
#[lean_obj::lean_export("Lake.Toml.chAtom.parenthesizer._redArg", world, boxed)]
pub fn ch_atom_parenthesizer_red_arg(st: &Obj) -> Obj {
    parenthesizer_visit_token_red_arg(st)
}

/// `Lake.Toml.lit.parenthesizer._redArg`: `visitToken`.
#[lean_obj::lean_export("Lake.Toml.lit.parenthesizer._redArg", world, boxed)]
pub fn lit_parenthesizer_red_arg(st: &Obj) -> Obj {
    parenthesizer_visit_token_red_arg(st)
}

/// `Lake.Toml.strAtom.parenthesizer._redArg`: `visitToken`.
#[lean_obj::lean_export("Lake.Toml.strAtom.parenthesizer._redArg", world, boxed)]
pub fn str_atom_parenthesizer_red_arg(st: &Obj) -> Obj {
    parenthesizer_visit_token_red_arg(st)
}

/// `Lake.Toml.lit.formatter._redArg kind`: `visitAtom kind`.
#[lean_obj::lean_export("Lake.Toml.lit.formatter._redArg", world, boxed)]
pub fn lit_formatter_red_arg(
    kind: Obj,
    ctx: &Obj,
    st_ref: &Obj,
    core_ctx: &Obj,
    core_st: &Obj,
) -> Obj {
    formatter_visit_atom(kind, ctx, st_ref, core_ctx, core_st)
}

/// `Lake.Toml.strAtom.formatter._redArg s`: `symbolNoAntiquot.formatter s`.
#[lean_obj::lean_export("Lake.Toml.strAtom.formatter._redArg", world, boxed)]
pub fn str_atom_formatter_red_arg(
    s: Obj,
    ctx: &Obj,
    st_ref: &Obj,
    core_ctx: &Obj,
    core_st: &Obj,
) -> Obj {
    formatter_symbol_no_antiquot(s, ctx, st_ref, core_ctx, core_st)
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn and_then_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_instAndThenParserFn__lake___lam__0" / 4;
}

/// `Lake.Toml.instAndThenParserFn_lake`: `⟨ParserFn.andThen⟩` (`andThenFn`).
#[lean_obj::lean_export("Lake.Toml.instAndThenParserFn_lake", module = "Lake.Toml.ParserUtil")]
pub fn inst_and_then_parser_fn() -> Obj {
    and_then_pap().into_obj()
}

/// `Lake.Toml.instAndThenParserFn_lake._lam_0`: `andThenFn p q`: `q` runs on the state `p` left
/// when `p` set no error.
#[lean_obj::lean_export("Lake.Toml.instAndThenParserFn_lake._lam_0")]
pub fn inst_and_then_parser_fn_lam_0(p: Obj, q: Obj, c: Obj, s: Obj) -> Obj {
    let s = Closure::from_obj(p).into_apply(vec![c.clone(), s]);
    // `ParserState.errorMsg` (field 4), `none` when the parser succeeded
    if s.ctor().expect("a ParserState").field(4).ctor().is_none() {
        Closure::from_obj(q).into_apply(vec![Obj::boxed(0), c, s])
    } else {
        s
    }
}
