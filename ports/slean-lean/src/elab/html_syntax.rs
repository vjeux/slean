//! Port of Lean v4.37.0's `src/Lean/Data/Html/Syntax.lean` (Copyright Lean FRO LLC, Apache 2.0):
//! the functions of the HTML parsers (`satisfyCharFn`, `parseFirstMany`, `rawSymbol`, the
//! interpolations, comments, elements and content), character reference decoding and the
//! normalization of text runs, and the hand-written formatter and parenthesizer combinators
//! (`parseFirstMany`, `rawSymbol`, `content`, `contentItem`). The parsers that are constants
//! (`tagName`, `attrName`, `attrVal`, `attr`, `text`, `comment`, `content`, `element`, `html%`),
//! the compiler-made formatters and parenthesizers (the grammar generator's) and the
//! monad-generic views stay compiled.

use crate::data::names::{name, name_fresh};
use crate::elab::port_util::text;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::core::{Sum, SumView};
use lean_types::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoApi as _, SourceInfoView, Syntax, SyntaxApi as _,
    SyntaxView, TSyntax,
};
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::data::html::syntax::{
    TextAcc, TextAccApi as _, TextCommentsView, TextCommentsViewApi as _,
};
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::lean::parser::types::{
    CacheableParserContextApi as _, FirstTokens, FirstTokensApi as _, InputContextApi as _, Parser,
    ParserApi as _, ParserContext, ParserContextApi as _, ParserContextCoreApi as _, ParserInfo,
    ParserInfoApi as _, ParserState, ParserStateApi as _,
};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;

lean_obj::global! {
    /// `Lean.Html.Syntax.tagName`
    pub static TAG_NAME: lean_types::lean::parser::types::Parser = "l_Lean_Html_Syntax_tagName";
    /// `Lean.Html.Syntax.attr`
    pub static ATTR: lean_types::lean::parser::types::Parser = "l_Lean_Html_Syntax_attr";
    /// `Lean.Html.Syntax.comment`
    pub static COMMENT: lean_types::lean::parser::types::Parser = "l_Lean_Html_Syntax_comment";
    /// `Lean.Html.Syntax.text`
    pub static TEXT: lean_types::lean::parser::types::Parser = "l_Lean_Html_Syntax_text";
}

// ## Positions and characters

fn idx(p: &PosRaw) -> usize {
    Nat::cast_ref(p.as_obj())
        .to_u64()
        .map_or(usize::MAX, |n| n as usize)
}
fn pos(n: usize) -> PosRaw {
    PosRaw::from_obj(Nat::from_u64(n as u64).into_obj())
}
/// `String.Pos.Raw.get s p`: the character starting at byte `p`, else the default `'A'`.
fn raw_get(s: &str, p: usize) -> char {
    if p < s.len() && s.is_char_boundary(p) {
        s[p..].chars().next().unwrap()
    } else {
        'A'
    }
}
/// `String.Pos.Raw.next s p`.
fn raw_next(s: &str, p: usize) -> usize {
    p + raw_get(s, p).len_utf8()
}
fn input_string(c: &ParserContext) -> &LString {
    c.to_parser_context_core().to_input_context().input_string()
}
/// `InputContext.atEnd c i`: `i ≥ c.endPos`.
fn at_end(c: &ParserContext, i: usize) -> bool {
    i >= idx(c.to_parser_context_core().to_input_context().end_pos())
}
fn str_list(xs: &[&str]) -> lean_types::List<LString> {
    lean_types::List::from_vec(xs.iter().map(|s| LString::new(s)).collect())
}
fn apply_pred(p: &Closure, c: char) -> bool {
    p.apply1(Obj::boxed(c as usize)).unbox() != Some(0)
}
fn html_kind(k: &str) -> Name {
    name_fresh(&["Lean", "Html", "Syntax", k])
}
// The parsers' functions are closures of Lean's own lambdas, as the compiled code builds them:
// those of this module exported from here (`lambdas`), the others Lean.Parser's. A parser is
// stored in the parser tables, which snapshots compact, so it holds no Rust closure.
lean_obj::import! {
    /// `rawSymbol`'s body, over `sym` and `expected`.
    pap fn raw_symbol_lam_0_pap(sym: Obj, expected: Obj) -> Closure = "l_Lean_Html_Syntax_rawSymbol___lam__0___boxed" / 4;
    /// `Lean.Parser.rawFn fn trailingWs`.
    pap fn raw_fn_pap(f: Obj, trailing_ws: Obj) -> Closure = "l_Lean_Parser_rawFn___boxed" / 4;
    /// `parseFirstMany`'s function, over `expected`, `firstP`, `manyP` and `kind`.
    pap fn parse_first_many_lam_0_pap(expected: Obj, first_p: Obj, many_p: Obj, kind: Obj) -> Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__0" / 6;
    /// `{}`'s `collectTokens` (the identity).
    pap fn info_lam_1_pap() -> Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1___boxed" / 1;
    /// `{}`'s `collectKinds` (the identity).
    pap fn info_lam_2_pap() -> Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2___boxed" / 1;
    /// `satisfyCharFn p expected`.
    pap fn satisfy_char_fn_pap(p: Obj, expected: Obj) -> Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___boxed" / 4;
    /// `Lean.Parser.takeWhileFn p`.
    pap fn take_while_fn_pap(p: Obj) -> Closure = "l_Lean_Parser_takeWhileFn___boxed" / 3;
    /// `Lean.Parser.manyAux p`.
    pap fn many_aux_pap(p: Obj) -> Closure = "l_Lean_Parser_manyAux" / 3;
    /// `Lean.Parser.nodeFn kind p`.
    pap fn node_fn_pap(kind: Obj, p: Obj) -> Closure = "l_Lean_Parser_nodeFn" / 4;
    /// `contentWith`'s function, over the kind, the items' and the antiquotation's functions and
    /// the node's.
    pap fn content_with_lam_0_pap(kind: Obj, many: Obj, antiquot_fn: Obj, content_fn: Obj) -> Closure = "l_Lean_Html_Syntax_contentWith___lam__0" / 6;
    /// `contentItemFn`.
    pap fn content_item_fn_pap() -> Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn" / 2;
}
/// `{}` : `ParserInfo` (`collectTokens`/`collectKinds` the identity, first tokens unknown), a
/// closed term (spec 002 FR16).
static DEFAULT_INFO: lean_obj::LeanLazy<ParserInfo> = lean_obj::LeanLazy::new(|| {
    ParserInfo::mk(
        info_lam_1_pap().into_obj(),
        info_lam_2_pap().into_obj(),
        FirstTokens::unknown(),
    )
});
fn run(p: &Parser, c: ParserContext, s: ParserState) -> ParserState {
    ParserState::from_obj(Closure::cast_ref(p.r#fn()).apply2(c.into_obj(), s.into_obj()))
}

// ## Helpers

/// `satisfyCharFn p expected` (private): one character satisfying `p`, else an error naming
/// the unexpected character.
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.satisfyCharFn",
    boxed
)]
pub fn satisfy_char_fn(
    p: Obj,
    expected: lean_types::List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let i = idx(s.pos());
    if at_end(c, i) {
        return crate::parser::safe::entries::parser_state_mk_eoi_error(s, expected);
    }
    let input = input_string(c).as_str();
    let ch = raw_get(input, i);
    if apply_pred(Closure::cast_ref(&p), ch) {
        let next = raw_next(input, i);
        s.with_pos(pos(next))
    } else {
        crate::parser::safe::entries::parser_state_mk_unexpected_error(
            s,
            LString::new(&format!("unexpected character '{ch}'")),
            expected,
            true,
        )
    }
}

/// `parseFirstMany kind expected firstP manyP` (private): one character matching `firstP`, then
/// any matching `manyP`, then trailing whitespace, as an atom in a `kind` node.
#[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.parseFirstMany")]
pub fn parse_first_many(kind: Name, expected: LString, first_p: Obj, many_p: Obj) -> Parser {
    let f = parse_first_many_lam_0_pap(
        expected.into_obj(),
        first_p,
        many_p,
        kind.clone().into_obj(),
    );
    let info = crate::parser::safe::entries::node_info(kind, DEFAULT_INFO.get().clone());
    Parser::mk(info, f.into_obj())
}

/// `subsyntaxNodeAtom s b e` (private): the atom spanning bytes `b` to `e` of `s`'s atom, for
/// error positions.
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.subsyntaxNodeAtom",
    boxed
)]
pub fn subsyntax_node_atom(s: &Syntax, b: &PosRaw, e: &PosRaw) -> Syntax {
    if let SyntaxView::Node { args, .. } = s.view()
        && args.len() == 1
        && let SyntaxView::Atom { info, val } = args.get(0).unwrap().view()
        && let SourceInfoView::Original { pos: p, .. } = info.view()
    {
        let p = idx(p);
        return Syntax::atom(
            SourceInfo::synthetic(pos(p + idx(b)), pos(p + idx(e)), true),
            slean_rt::string::utf8_extract(
                val,
                ::lean_obj::retype_ref(b),
                ::lean_obj::retype_ref(e),
            ),
        );
    }
    s.clone()
}

// ## Character references

/// `throwErrorAt ref msg` in `CoreM`.
fn throw_error_at<T>(m: &mut CoreM<'_>, r: Syntax, msg: MessageData) -> CoreResult<T> {
    let r = slean_init::core_data::init::prelude::replace_ref(&r, m.ctx().r#ref());
    let act = Closure::cast_ref(
        crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
            .get()
            .as_obj(),
    )
    .apply1(msg.into_obj());
    let msg = Closure::from_obj(act)
        .into_call(m, vec![])
        .map_err(Exception::from_obj)?;
    Err(Exception::error(r, MessageData::from_obj(msg)))
}

/// `decodeCharacterReferenceAt.skipAlphanum s i` (private): past the ASCII alphanumerics at `i`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.decodeCharacterReferenceAt.skipAlphanum",
    boxed
)]
pub fn skip_alphanum(s: &LString, i: PosRaw) -> PosRaw {
    let st = s.as_str();
    let mut i = idx(&i);
    while i < st.len() && raw_get(st, i).is_ascii_alphanumeric() {
        i = raw_next(st, i);
    }
    pos(i)
}

/// `Lean.Html.Syntax.decodeCharacterReferenceAt s i refAt`: the character reference at the `&` at
/// `i`, decoded, and the position after its `;`; errors are reported at `refAt`'s subsyntax.
#[lean_obj::lean_export("Lean.Html.Syntax.decodeCharacterReferenceAt", boxed)]
pub fn decode_character_reference_at(
    m: &mut CoreM<'_>,
    s: &LString,
    i: PosRaw,
    ref_at: Obj,
) -> CoreResult<lean_types::Prod<LString, PosRaw>> {
    let ref_at = Closure::from_obj(ref_at);
    let st = s.as_str();
    let ref_at_ =
        |a: usize, b: usize| Syntax::from_obj(ref_at.apply2(pos(a).into_obj(), pos(b).into_obj()));
    let extract = |a: usize, b: usize| {
        slean_rt::string::utf8_extract(
            s,
            ::lean_obj::retype_ref(&pos(a)),
            ::lean_obj::retype_ref(&pos(b)),
        )
    };
    let i = idx(&i);
    let j = raw_next(st, i);
    let k = if raw_get(st, j) == '#' {
        raw_next(st, j)
    } else {
        j
    };
    let body_end = idx(&skip_alphanum(s, pos(k)));
    if raw_get(st, body_end) != ';' {
        use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi as _};
        use lean_types::lean::meta::try_this::{
            Suggestion as TryThisSuggestion, SuggestionApi as _, SuggestionText,
            SuggestionTextApi as _,
        };
        let suggestion = Suggestion::mk(
            TryThisSuggestion::mk(
                SuggestionText::string(LString::new("&amp;")),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
            ),
            lean_types::Option::none(),
            lean_types::Option::none(),
            DiffGranularity::from_repr(0),
        );
        let hint = crate::meta::hint::exports::message_data_hint(
            m,
            text("Escape the ampersand"),
            &LArray::from_vec(vec![suggestion]),
            lean_types::Option::some(ref_at_(i, j)),
            lean_types::Option::none(),
            false,
        )?;
        let msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    text("Unterminated HTML character reference '"),
                    crate::data::vocab::message_format::string_to_message_data_port(extract(
                        i, body_end,
                    )),
                ),
                text("'"),
            ),
            hint,
        );
        return throw_error_at(m, ref_at_(i, body_end), msg);
    }
    let ref_end = raw_next(st, body_end);
    match crate::data::data::html::character_reference_q(extract(j, body_end)).get() {
        Some(val) => Ok(lean_types::Prod::new(val.clone(), pos(ref_end))),
        None => {
            let kind = if raw_get(st, j) == '#' {
                "numeric"
            } else {
                "named"
            };
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text("Invalid HTML "),
                            crate::data::vocab::message_format::string_to_message_data_port(
                                LString::new(kind),
                            ),
                        ),
                        text(" character reference `"),
                    ),
                    crate::data::vocab::message_format::string_to_message_data_port(extract(
                        i, ref_end,
                    )),
                ),
                text("`"),
            );
            throw_error_at(m, ref_at_(i, ref_end), msg)
        }
    }
}

/// `Lean.Html.Syntax.decodeCharacterReferences ref`: the string literal's value with its
/// character references decoded.
#[lean_obj::lean_export("Lean.Html.Syntax.decodeCharacterReferences", boxed)]
pub fn decode_character_references(m: &mut CoreM<'_>, r: TSyntax) -> CoreResult<LString> {
    let s = slean_init::core_data::init::meta::defs::tsyntax_get_string(&r);
    decode_character_references_go(m, r, &s, pos(0), LString::new(""))
}

/// `decodeCharacterReferences.go ref s i out` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.decodeCharacterReferences.go",
    boxed
)]
pub fn decode_character_references_go(
    m: &mut CoreM<'_>,
    r: TSyntax,
    s: &LString,
    i: PosRaw,
    out: LString,
) -> CoreResult<LString> {
    let st = s.as_str();
    let mut i = idx(&i);
    let mut out = out.as_str().to_string();
    while i < st.len() {
        let c = raw_get(st, i);
        if c == '&' {
            // The syntax is the closure's capture (spec 003 FR13).
            let ref_at = Closure::from_fn_with(vec![r.clone().into_obj()], 2, |caps, mut args| {
                let r0 = Syntax::cast_ref(&caps[0]);
                let e = PosRaw::from_obj(args.pop().expect("the end"));
                let b = PosRaw::from_obj(args.pop().expect("the start"));
                subsyntax_node_atom(r0, &pos(idx(&b) + 1), &pos(idx(&e) + 1)).into_obj()
            });
            let p = decode_character_reference_at(m, s, pos(i), ref_at.into_obj())?;
            out.push_str(p.fst().as_str());
            i = idx(p.snd());
        } else {
            out.push(c);
            i = raw_next(st, i);
        }
    }
    Ok(LString::new(&out))
}

// ## Raw symbols and interpolations

/// `Lean.Html.Syntax.rawSymbol sym trailingWs expected`: `sym` as an atom, without the token
/// table; trailing whitespace stored in it only if `trailingWs`.
#[lean_obj::lean_export("Lean.Html.Syntax.rawSymbol", boxed)]
pub fn raw_symbol(sym: LString, trailing_ws: bool, expected: lean_types::List<LString>) -> Parser {
    let body = raw_symbol_lam_0_pap(sym.into_obj(), expected.into_obj());
    let f = raw_fn_pap(body.into_obj(), Obj::boxed(trailing_ws as usize));
    Parser::mk(DEFAULT_INFO.get().clone(), f.into_obj())
}

/// `rawSymbol`'s body (its `_lam_0`): `sym` at the position, else an error naming `expected`.
fn raw_symbol_body(
    sym: &LString,
    expected: lean_types::List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let i = idx(s.pos());
    let input = input_string(c);
    let j = i + sym.as_str().len();
    if j <= idx(c.to_parser_context_core().to_input_context().end_pos())
        && slean_rt::string::utf8_extract(
            input,
            ::lean_obj::retype_ref(&pos(i)),
            ::lean_obj::retype_ref(&pos(j)),
        )
        .as_str()
            == sym.as_str()
    {
        return crate::parser::safe::entries::parser_state_set_pos(s, pos(j));
    }
    if at_end(c, i) {
        crate::parser::safe::entries::parser_state_mk_eoi_error(s, expected)
    } else {
        let ch = raw_get(input.as_str(), i);
        crate::parser::safe::entries::parser_state_mk_unexpected_error(
            s,
            LString::new(&format!("unexpected character '{ch}'")),
            expected,
            true,
        )
    }
}

/// `rawSymbol sym` with its default `expected` (`['sym']`).
fn raw_symbol_default(sym: &str, trailing_ws: bool) -> Parser {
    raw_symbol(
        LString::new(sym),
        trailing_ws,
        str_list(&[&format!("'{sym}'")]),
    )
}

/// `termParser 0`, a closed term of `interpWith` (spec 002 FR16).
static TERM_PARSER_0: lean_obj::LeanLazy<Parser> =
    lean_obj::LeanLazy::new(|| crate::parser::safe::entries::term_parser(Nat::small(0)));

/// `Lean.Html.Syntax.interpWith kind openSym trailingWs`: a Lean term between `openSym` and `}`.
#[lean_obj::lean_export("Lean.Html.Syntax.interpWith", boxed)]
pub fn interp_with(kind: Name, open_sym: LString, trailing_ws: bool) -> Parser {
    let open = raw_symbol(
        open_sym.clone(),
        true,
        str_list(&[&format!("'{}'", open_sym.as_str())]),
    );
    let close = raw_symbol_default("}", trailing_ws);
    crate::parser::safe::entries::node(
        kind,
        crate::parser::safe::entries::andthen(
            open,
            crate::parser::safe::entries::andthen(TERM_PARSER_0.get().clone(), close),
        ),
    )
}

/// `Lean.Html.Syntax.interp trailingWs`: `{ term }`.
#[lean_obj::lean_export("Lean.Html.Syntax.interp", boxed)]
pub fn interp(trailing_ws: bool) -> Parser {
    interp_with(html_kind("interp"), LString::new("{"), trailing_ws)
}

/// `Lean.Html.Syntax.interpMany trailingWs`: `{... term }`.
#[lean_obj::lean_export("Lean.Html.Syntax.interpMany", boxed)]
pub fn interp_many(trailing_ws: bool) -> Parser {
    interp_with(html_kind("interpMany"), LString::new("{..."), trailing_ws)
}

// ## Text content

/// `text.isTextChar c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.text.isTextChar",
    boxed
)]
pub fn is_text_char(c: char) -> bool {
    (!crate::data::data::html::is_control(c) || crate::data::data::html::is_ascii_whitespace(c))
        && !crate::data::data::html::is_non_character(c)
        && !['{', '}', '<'].contains(&c)
}

/// `TextAcc.flushWs acc` (private): one space for pending whitespace, unless it holds a newline
/// at the start.
#[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.TextAcc.flushWs")]
pub fn flush_ws(acc: TextAcc) -> TextAcc {
    let keep = acc.pending_ws() && !(acc.out().as_str().is_empty() && acc.pending_newline());
    let out = if keep {
        LString::new(&format!("{} ", acc.out().as_str()))
    } else {
        acc.out().clone()
    };
    acc.with_out(out)
        .with_pending_ws(false)
        .with_pending_newline(false)
}

/// `TextAcc.finish acc` (private): the text, trailing whitespace dropped if it holds a newline,
/// else collapsed.
#[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.TextAcc.finish")]
pub fn finish(acc: TextAcc) -> LString {
    if acc.pending_newline() {
        acc.out().clone()
    } else {
        flush_ws(acc).out().clone()
    }
}

/// `viewNodeAtom t` for a text node: its atom's value.
fn text_atom(m: &mut CoreM<'_>, t: &TSyntax) -> CoreResult<LString> {
    if let SyntaxView::Node { args, .. } = Syntax::cast_ref(t.as_obj()).view()
        && args.len() == 1
        && let SyntaxView::Atom { val, .. } = args.get(0).unwrap().view()
    {
        return Ok(val.clone());
    }
    // `Elab.throwUnsupportedSyntax`.
    let _ = m;
    Err(Exception::internal(
        crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
            .get()
            .clone(),
        lean_types::lean::data::kv_map::KVMap::from_obj(Obj::boxed(0)),
    ))
}

/// `TextAcc.push acc t` (private): `t`'s text normalized onto `acc`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.TextAcc.push",
    boxed
)]
pub fn push(m: &mut CoreM<'_>, acc: TextAcc, t: TSyntax) -> CoreResult<TextAcc> {
    let s = text_atom(m, &t)?;
    push_go(m, t, &s, pos(0), acc)
}

/// `TextAcc.push.go t s i acc` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.TextAcc.push.go",
    boxed
)]
pub fn push_go(
    m: &mut CoreM<'_>,
    t: TSyntax,
    s: &LString,
    i: PosRaw,
    acc: TextAcc,
) -> CoreResult<TextAcc> {
    let st = s.as_str();
    let mut i = idx(&i);
    let mut acc = acc;
    while i < st.len() {
        let c = raw_get(st, i);
        let j = raw_next(st, i);
        if c == '\n' || c == '\r' {
            acc = acc.with_pending_ws(true).with_pending_newline(true);
            i = j;
        } else if crate::data::data::html::is_ascii_whitespace(c) {
            acc = acc.with_pending_ws(true);
            i = j;
        } else {
            acc = flush_ws(acc);
            if c == '&' {
                // The syntax is the closure's capture (spec 003 FR13).
                let ref_at =
                    Closure::from_fn_with(vec![t.clone().into_obj()], 2, |caps, mut args| {
                        let t0 = Syntax::cast_ref(&caps[0]);
                        let e = PosRaw::from_obj(args.pop().expect("the end"));
                        let b = PosRaw::from_obj(args.pop().expect("the start"));
                        subsyntax_node_atom(t0, &b, &e).into_obj()
                    });
                let p = decode_character_reference_at(m, s, pos(i), ref_at.into_obj())?;
                let out = LString::new(&format!("{}{}", acc.out().as_str(), p.fst().as_str()));
                acc = acc.with_out(out);
                i = idx(p.snd());
            } else {
                let out = LString::new(&format!("{}{c}", acc.out().as_str()));
                acc = acc.with_out(out);
                i = j;
            }
        }
    }
    Ok(acc)
}

// ## Comments

/// `commentContentsFn` (private): the comment's contents through `-->`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.commentContentsFn",
    boxed
)]
pub fn comment_contents_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let input = input_string(c).as_str();
    let mut s = s;
    loop {
        let i = idx(s.pos());
        if at_end(c, i) {
            return crate::parser::safe::entries::parser_state_mk_eoi_error(
                s,
                str_list(&["'-->' (end of HTML comment)"]),
            );
        }
        let at = |k: usize| raw_get(input, i + k);
        if raw_get(input, i) == '-' && at(1) == '-' {
            if at(2) == '>' {
                return crate::parser::safe::entries::parser_state_set_pos(s, pos(i + 3));
            } else if at(2) == '!' && at(3) == '>' {
                return crate::parser::safe::entries::parser_state_mk_unexpected_error(
                    s,
                    LString::new("HTML comment may not contain '--!>'"),
                    lean_types::List::nil(),
                    true,
                );
            }
        } else if raw_get(input, i) == '<' && at(1) == '!' && at(2) == '-' && at(3) == '-' {
            return crate::parser::safe::entries::parser_state_mk_unexpected_error(
                s,
                LString::new("HTML comment may not contain '<!--'"),
                lean_types::List::nil(),
                true,
            );
        }
        let next = raw_next(input, i);
        s = crate::parser::safe::entries::parser_state_set_pos(s, pos(next));
    }
}

/// `commentFn` (private): `<!--`, then the contents.
#[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.commentFn", boxed)]
pub fn comment_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let input = input_string(c).as_str();
    let i = idx(s.pos());
    let at = |k: usize| raw_get(input, i + k);
    if at(0) != '<' || at(1) != '!' || at(2) != '-' || at(3) != '-' {
        return crate::parser::safe::entries::parser_state_mk_error(s, LString::new("<!--"));
    }
    comment_contents_fn(
        c,
        crate::parser::safe::entries::parser_state_set_pos(s, pos(i + 4)),
    )
}

// ## Tag and attribute names

/// `tagName.isTagNameChar c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.tagName.isTagNameChar",
    boxed
)]
pub fn is_tag_name_char(c: char) -> bool {
    !crate::data::data::html::is_ascii_whitespace(c) && c as u32 != 0 && !['/', '>'].contains(&c)
}

/// `attrName.isAttrNameFirstChar c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameFirstChar",
    boxed
)]
pub fn is_attr_name_first_char(c: char) -> bool {
    is_attr_name_char(c) && c != '{'
}

/// `attrName.isAttrNameChar c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar",
    boxed
)]
pub fn is_attr_name_char(c: char) -> bool {
    !crate::data::data::html::is_control(c)
        && ![' ', '"', '\'', '>', '/', '='].contains(&c)
        && !crate::data::data::html::is_non_character(c)
}

// ## Elements and content

/// `elementWith.expected` (private).
pub fn element_with_expected() -> lean_types::List<LString> {
    str_list(&["attribute", "'/>'", "'>'"])
}

/// `Lean.Html.Syntax.elementWith content`: `<tag attr*/>` or `<tag attr*>content</tag>`.
#[lean_obj::lean_export("Lean.Html.Syntax.elementWith")]
pub fn element_with(content: Parser) -> Parser {
    /// `rawSymbol "<"`.
    static OPEN: lean_obj::LeanLazy<Parser> =
        lean_obj::LeanLazy::new(|| raw_symbol_default("<", false));
    /// `many (skip >> attr)`.
    static ATTRS: lean_obj::LeanLazy<Parser> = lean_obj::LeanLazy::new(|| {
        crate::grammar::extra::many(crate::parser::safe::entries::andthen(
            crate::lean_globals::lean::parser::basic::SKIP.get().clone(),
            ATTR.get().clone(),
        ))
    });
    /// `rawSymbol "/>" (expected := expected)`.
    static SELF_CLOSE: lean_obj::LeanLazy<Parser> =
        lean_obj::LeanLazy::new(|| raw_symbol(LString::new("/>"), false, element_with_expected()));
    /// `rawSymbol ">" (expected := expected)`.
    static GT: lean_obj::LeanLazy<Parser> =
        lean_obj::LeanLazy::new(|| raw_symbol(LString::new(">"), false, element_with_expected()));
    /// `rawSymbol "</" >> tagName >> rawSymbol ">"`.
    static END_TAG: lean_obj::LeanLazy<Parser> = lean_obj::LeanLazy::new(|| {
        crate::parser::safe::entries::andthen(
            raw_symbol_default("</", false),
            crate::parser::safe::entries::andthen(
                TAG_NAME.get().clone(),
                raw_symbol_default(">", false),
            ),
        )
    });
    crate::parser::safe::entries::node(
        html_kind("element"),
        crate::parser::safe::entries::andthen(
            OPEN.get().clone(),
            crate::parser::safe::entries::andthen(
                TAG_NAME.get().clone(),
                crate::parser::safe::entries::andthen(
                    ATTRS.get().clone(),
                    crate::parser::safe::entries::orelse(
                        SELF_CLOSE.get().clone(),
                        crate::parser::safe::entries::andthen(
                            GT.get().clone(),
                            crate::parser::safe::entries::andthen(content, END_TAG.get().clone()),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// `Lean.Html.Syntax.contentWith itemFn`: a `content` node of `itemFn` items, antiquotable inside
/// quotations.
#[lean_obj::lean_export("Lean.Html.Syntax.contentWith")]
pub fn content_with(item_fn: Obj) -> Parser {
    /// `mkAntiquot "content" contentKind (anonymous := true)`.
    static ANTIQUOT: lean_obj::LeanLazy<Parser> = lean_obj::LeanLazy::new(|| {
        crate::parser::safe::entries::mk_antiquot(
            LString::new("content"),
            html_kind("content"),
            true,
            false,
        )
    });
    /// `elementWith skip`, `interpMany`, `interp`.
    static ELEMENT: lean_obj::LeanLazy<Parser> = lean_obj::LeanLazy::new(|| {
        element_with(crate::lean_globals::lean::parser::basic::SKIP.get().clone())
    });
    static INTERP_MANY: lean_obj::LeanLazy<Parser> = lean_obj::LeanLazy::new(|| interp_many(false));
    static INTERP: lean_obj::LeanLazy<Parser> = lean_obj::LeanLazy::new(|| interp(false));
    let kind = html_kind("content");
    let antiquot = ANTIQUOT.get();
    let many = many_aux_pap(item_fn);
    let content_fn = node_fn_pap(kind.clone().into_obj(), many.clone().into_obj());
    let f = content_with_lam_0_pap(
        kind.clone().into_obj(),
        many.into_obj(),
        antiquot.r#fn().clone(),
        content_fn.into_obj(),
    );
    let info = crate::parser::safe::entries::orelse_info(
        antiquot.info().clone(),
        crate::parser::safe::entries::node_info(
            kind,
            crate::parser::safe::entries::no_first_token_info(
                crate::parser::safe::entries::andthen_info(
                    ELEMENT.get().info().clone(),
                    crate::parser::safe::entries::andthen_info(
                        INTERP_MANY.get().info().clone(),
                        crate::parser::safe::entries::andthen_info(
                            INTERP.get().info().clone(),
                            crate::parser::safe::entries::andthen_info(
                                COMMENT.get().info().clone(),
                                TEXT.get().info().clone(),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    Parser::mk(info, f.into_obj())
}

/// `contentItemFn` (private): one content item, chosen by the next character.
#[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.contentItemFn")]
pub fn content_item_fn(c: ParserContext, s: ParserState) -> ParserState {
    let input = input_string(&c).as_str().to_string();
    let i = idx(s.pos());
    match raw_get(&input, i) {
        '<' => match raw_get(&input, i + 1) {
            '!' => run(&COMMENT.get().clone(), c, s),
            '/' => {
                crate::parser::safe::entries::parser_state_mk_error(s, LString::new("HTML content"))
            }
            _ => run(
                &element_with(content_with(content_item_fn_pap().into_obj())),
                c,
                s,
            ),
        },
        '{' => run(
            &crate::parser::safe::entries::orelse(interp_many(false), interp(false)),
            c,
            s,
        ),
        _ => run(&TEXT.get().clone(), c, s),
    }
}

/// The exported lambdas of the parsers' functions.
/// The hand-written formatter and parenthesizer combinators (`parseFirstMany`, `rawSymbol`, and
/// the partial `content`/`contentItem` ones), as the compiled code builds them. The
/// compiler-made formatters of the module's other parsers are the grammar generator's.
pub mod pp_combinators {
    use super::*;
    use lean_obj::{LeanLazy, Value};
    use lean_types::monad::{CoreM, FormatterM, ParenthesizerM};

    type R = Result<Obj, Exception>;

    /// `Syntax.MonadTraverser.getCur` at `FormatterM`: the traverser's current node.
    fn get_cur_formatter(m: &mut FormatterM<'_>) -> Result<Syntax, Exception> {
        use lean_types::lean::pretty_printer::formatter::FormatterStateApi;
        use lean_types::lean::syntax::TraverserApi;
        Ok(m.with_state(|s| s.stx_trav().cur().clone()))
    }
    /// `Syntax.MonadTraverser.getCur` at `ParenthesizerM`.
    fn get_cur_parenthesizer(m: &mut ParenthesizerM<'_>) -> Result<Syntax, Exception> {
        use lean_types::lean::pretty_printer::parenthesizer::StateApi;
        use lean_types::lean::syntax::TraverserApi;
        Ok(m.with_state(|s| s.stx_trav().cur().clone()))
    }
    /// `throwError msg` at `CoreM` (and the formatter's and parenthesizer's monads, which lift it):
    /// at the context's reference, the message with its context.
    fn throw_error_core<T>(m: &mut CoreM<'_>, msg: MessageData) -> Result<T, Exception> {
        use lean_types::lean::core_m::ContextApi;
        let r = m.ctx().r#ref().clone();
        super::throw_error_at(m, r, msg)
    }
    fn throw_error_formatter(m: &mut FormatterM<'_>, msg: MessageData) -> R {
        throw_error_core(m.inner_mut(), msg)
    }
    fn throw_error_parenthesizer(m: &mut ParenthesizerM<'_>, msg: MessageData) -> R {
        throw_error_core(m.inner_mut(), msg)
    }
    /// `content.formatter`'s body (its `_lam_0`): `checkKind contentKind`, then
    /// `contentItem.formatter` for each argument of the current node, under `visitArgs`.
    fn content_formatter_body() -> Closure {
        Closure::from_monadic_fn_with::<lean_types::monad::FormatterFamily>(vec![], 0, |m, _, _| {
            (|| -> R {
                crate::pp::formatter::entries3::check_kind(m, CONTENT_KIND.get().clone())?;
                let n =
                    slean_init::core_data::init::prelude::syntax_get_args(&get_cur_formatter(m)?)
                        .len();
                let items = Closure::from_monadic_fn_with::<lean_types::monad::FormatterFamily>(
                    vec![],
                    0,
                    move |m, _, _| {
                        for _ in 0..n {
                            content_item_formatter(m).map_err(Value::into_obj)?;
                        }
                        Ok(Obj::boxed(0))
                    },
                );
                crate::pp::entries::visit_args(m, items.into_obj())
            })()
            .map_err(Value::into_obj)
        })
    }
    /// `content.parenthesizer`'s body (its `_lam_0`).
    fn content_parenthesizer_body() -> Closure {
        Closure::from_monadic_fn_with::<lean_types::monad::ParenthesizerFamily>(
            vec![],
            0,
            |m, _, _| {
                (|| -> R {
                    crate::pp::parenthesizer::entries3::check_kind(m, CONTENT_KIND.get().clone())?;
                    let n = slean_init::core_data::init::prelude::syntax_get_args(
                        &get_cur_parenthesizer(m)?,
                    )
                    .len();
                    let items = Closure::from_monadic_fn_with::<
                        lean_types::monad::ParenthesizerFamily,
                    >(vec![], 0, move |m, _, _| {
                        for _ in 0..n {
                            content_item_parenthesizer(m).map_err(Value::into_obj)?;
                        }
                        Ok(Obj::boxed(0))
                    });
                    crate::pp::paren_entries::visit_args(m, items.into_obj())
                })()
                .map_err(Value::into_obj)
            },
        )
    }

    lean_obj::import! {
        fn visit_atom(m: &mut FormatterM<'_>, k: Name) -> Result<Obj, Exception> = "l_Lean_PrettyPrinter_Formatter_visitAtom"(k, m..4);
        fn reset_lead_word(m: &mut FormatterM<'_>) -> Result<Obj, Exception> = "l_Lean_PrettyPrinter_Formatter_resetLeadWord"(m..4);
        fn symbol_no_antiquot_formatter(m: &mut FormatterM<'_>, sym: LString) -> Result<Obj, Exception> = "l_Lean_PrettyPrinter_Formatter_symbolNoAntiquot_formatter"(sym, m..4);
        fn orelse_formatter(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> Result<Obj, Exception> = "l_Lean_PrettyPrinter_Formatter_orelse_formatter"(p1, p2, m..4);
        fn text_formatter(m: &mut FormatterM<'_>) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_text_formatter"(m..4);
        fn comment_formatter(m: &mut FormatterM<'_>) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_comment_formatter"(m..4);
        fn interp_formatter(m: &mut FormatterM<'_>, many: bool) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_interp_formatter"(many, m..4);
        fn interp_many_formatter(m: &mut FormatterM<'_>, many: bool) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_interpMany_formatter"(many, m..4);
        fn element_with_formatter(m: &mut FormatterM<'_>, content: Obj) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_elementWith_formatter"(content, m..4);
        fn visit_token(m: &mut ParenthesizerM<'_>) -> Result<Obj, Exception> = "l_Lean_PrettyPrinter_Parenthesizer_visitToken"(m..4);
        fn symbol_no_antiquot_parenthesizer(m: &mut ParenthesizerM<'_>, sym: LString) -> Result<Obj, Exception> = "l_Lean_PrettyPrinter_Parenthesizer_symbolNoAntiquot_parenthesizer"(sym, m..4);
        fn with_antiquot_parenthesizer(m: &mut ParenthesizerM<'_>, p1: Obj, p2: Obj) -> Result<Obj, Exception> = "l_Lean_PrettyPrinter_Parenthesizer_withAntiquot_parenthesizer"(p1, p2, m..4);
        fn interp_parenthesizer(m: &mut ParenthesizerM<'_>, many: bool) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_interp_parenthesizer"(many, m..4);
        fn interp_many_parenthesizer(m: &mut ParenthesizerM<'_>, many: bool) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_interpMany_parenthesizer"(many, m..4);
        fn element_with_parenthesizer(m: &mut ParenthesizerM<'_>, content: Obj) -> Result<Obj, Exception> = "l_Lean_Html_Syntax_elementWith_parenthesizer"(content, m..4);
        pap fn mk_antiquot_formatter_pap(name: Obj, kind: Obj, anonymous: Obj, pseudo: Obj) -> Closure = "l_Lean_PrettyPrinter_Formatter_mkAntiquot_formatter_x27___boxed" / 9;
        pap fn mk_antiquot_parenthesizer_pap(name: Obj, kind: Obj, anonymous: Obj, pseudo: Obj) -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_mkAntiquot_parenthesizer_x27___boxed" / 9;
        pap fn content_formatter_pap() -> Closure = "l_Lean_Html_Syntax_content_formatter___boxed" / 5;
        pap fn content_parenthesizer_pap() -> Closure = "l_Lean_Html_Syntax_content_parenthesizer___boxed" / 5;
    }

    fn kind(s: &str) -> Name {
        slean_init::core_data::init::prelude::name_mk_str4(
            LString::new("Lean"),
            LString::new("Html"),
            LString::new("Syntax"),
            LString::new(s),
        )
    }
    static CONTENT_KIND: LeanLazy<Name> = LeanLazy::new(|| kind("content"));
    static TEXT_KIND: LeanLazy<Name> = LeanLazy::new(|| kind("text"));
    static COMMENT_KIND: LeanLazy<Name> = LeanLazy::new(|| kind("comment"));
    static INTERP_KIND: LeanLazy<Name> = LeanLazy::new(|| kind("interp"));
    static INTERP_MANY_KIND: LeanLazy<Name> = LeanLazy::new(|| kind("interpMany"));
    static ELEMENT_KIND: LeanLazy<Name> = LeanLazy::new(|| kind("element"));
    /// `content.formatter._closed_0`/`content.parenthesizer._closed_0`: the antiquotation
    /// combinators for `content`.
    static CONTENT_ANTIQUOT_F: LeanLazy<Obj> = LeanLazy::new(|| {
        mk_antiquot_formatter_pap(
            LString::new("content").into_obj(),
            CONTENT_KIND.get().clone().into_obj(),
            Obj::boxed(1),
            Obj::boxed(0),
        )
        .into_obj()
    });
    static CONTENT_ANTIQUOT_P: LeanLazy<Obj> = LeanLazy::new(|| {
        mk_antiquot_parenthesizer_pap(
            LString::new("content").into_obj(),
            CONTENT_KIND.get().clone().into_obj(),
            Obj::boxed(1),
            Obj::boxed(0),
        )
        .into_obj()
    });
    static MSG_PRE: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "Unexpected syntax node kind `",
        ))
    });
    static MSG_POST: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "` in HTML content",
        ))
    });
    fn unexpected_kind(k: Name) -> MessageData {
        let m = MessageData::compose(
            MSG_PRE.get().clone(),
            crate::data::vocab::message::message_of_name(k),
        );
        MessageData::compose(m, MSG_POST.get().clone())
    }

    /// `parseFirstMany.parenthesizer _ _ _ _ := Parenthesizer.visitToken`.
    #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.parseFirstMany.parenthesizer", boxed, red_arg(x5 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn parse_first_many_parenthesizer(
        m: &mut ParenthesizerM<'_>,
        _kind: &Name,
        _expected: &LString,
        _p1: &Obj,
        _p2: &Obj,
    ) -> R {
        visit_token(m)
    }
    /// `parseFirstMany.formatter kind _ _ _ := Formatter.visitAtom kind`.
    #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.parseFirstMany.formatter", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn parse_first_many_formatter(
        m: &mut FormatterM<'_>,
        kind: Name,
        _expected: &LString,
        _p1: &Obj,
        _p2: &Obj,
    ) -> R {
        visit_atom(m, kind)
    }
    /// `rawSymbol.parenthesizer sym _ _ := Parenthesizer.symbolNoAntiquot.parenthesizer sym`.
    #[lean_obj::lean_export("Lean.Html.Syntax.rawSymbol.parenthesizer", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn raw_symbol_parenthesizer(
        m: &mut ParenthesizerM<'_>,
        sym: LString,
        _trailing_ws: bool,
        _expected: &lean_types::List<LString>,
    ) -> R {
        symbol_no_antiquot_parenthesizer(m, sym)
    }
    /// `rawSymbol.formatter sym _ _`: no space after the symbol (`resetLeadWord`), then the symbol.
    #[lean_obj::lean_export("Lean.Html.Syntax.rawSymbol.formatter", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn raw_symbol_formatter(
        m: &mut FormatterM<'_>,
        sym: LString,
        _trailing_ws: bool,
        _expected: &lean_types::List<LString>,
    ) -> R {
        reset_lead_word(m)?;
        symbol_no_antiquot_formatter(m, sym)
    }
    /// `content.formatter`: the content node's items, through `withAntiquot`. Its body stays the
    /// compiled `_lam_0` (a closure over the formatter's raw monad slots), which runs
    /// `contentItem.formatter` (below) per item.
    #[lean_obj::lean_export("Lean.Html.Syntax.content.formatter", boxed, types(ret = "()"))]
    pub fn content_formatter(m: &mut FormatterM<'_>) -> R {
        let body = content_formatter_body();
        orelse_formatter(m, CONTENT_ANTIQUOT_F.get().clone(), body.into_obj())
    }
    /// `contentItem.formatter`: by the item's kind.
    #[lean_obj::lean_export("Lean.Html.Syntax.contentItem.formatter", boxed, types(ret = "()"))]
    pub fn content_item_formatter(m: &mut FormatterM<'_>) -> R {
        let k = slean_init::core_data::init::prelude::syntax_get_kind(get_cur_formatter(m)?);
        if k == *TEXT_KIND.get() {
            text_formatter(m)
        } else if k == *COMMENT_KIND.get() {
            comment_formatter(m)
        } else if k == *INTERP_KIND.get() {
            interp_formatter(m, false)
        } else if k == *INTERP_MANY_KIND.get() {
            interp_many_formatter(m, false)
        } else if k == *ELEMENT_KIND.get() {
            element_with_formatter(m, content_formatter_pap().into_obj())
        } else {
            throw_error_formatter(m, unexpected_kind(k))
        }
    }
    /// `content.parenthesizer`.
    #[lean_obj::lean_export("Lean.Html.Syntax.content.parenthesizer", boxed, types(ret = "()"))]
    pub fn content_parenthesizer(m: &mut ParenthesizerM<'_>) -> R {
        let body = content_parenthesizer_body();
        with_antiquot_parenthesizer(m, CONTENT_ANTIQUOT_P.get().clone(), body.into_obj())
    }
    /// `contentItem.parenthesizer`.
    #[lean_obj::lean_export("Lean.Html.Syntax.contentItem.parenthesizer", boxed, types(ret = "()"))]
    pub fn content_item_parenthesizer(m: &mut ParenthesizerM<'_>) -> R {
        let k = slean_init::core_data::init::prelude::syntax_get_kind(get_cur_parenthesizer(m)?);
        if k == *TEXT_KIND.get() || k == *COMMENT_KIND.get() {
            visit_token(m)
        } else if k == *INTERP_KIND.get() {
            interp_parenthesizer(m, false)
        } else if k == *INTERP_MANY_KIND.get() {
            interp_many_parenthesizer(m, false)
        } else if k == *ELEMENT_KIND.get() {
            element_with_parenthesizer(m, content_parenthesizer_pap().into_obj())
        } else {
            throw_error_parenthesizer(m, unexpected_kind(k))
        }
    }
}

pub mod lambdas {
    use super::*;

    /// `rawSymbol`'s `_lam_0` (over `sym` and `expected`).
    #[lean_obj::lean_export("Lean.Html.Syntax.rawSymbol._lam_0", boxed)]
    pub fn raw_symbol_lam_0(sym: &Obj, expected: Obj, c: &Obj, s: Obj) -> Obj {
        raw_symbol_body(
            LString::cast_ref(sym),
            lean_types::List::from_obj(expected),
            ParserContext::cast_ref(c),
            ParserState::from_obj(s),
        )
        .into_obj()
    }

    /// `parseFirstMany`'s `_lam_0`: `satisfyCharFn firstP [expected] >> takeWhileFn manyP`, then
    /// `mkNodeToken kind startPos`.
    #[lean_obj::lean_export(
        "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.parseFirstMany._lam_0"
    )]
    pub fn parse_first_many_lam_0(
        expected: Obj,
        first_p: Obj,
        many_p: Obj,
        kind: Obj,
        c: Obj,
        s: Obj,
    ) -> Obj {
        let s = ParserState::from_obj(s);
        let c = ParserContext::from_obj(c);
        let start_pos = s.pos().clone();
        let expected = lean_types::List::cons(LString::from_obj(expected), lean_types::List::nil());
        let sat = satisfy_char_fn_pap(first_p, expected.into_obj());
        let take = take_while_fn_pap(many_p);
        let s = crate::parser::safe::basic::andthen_fn(sat, take, c.clone(), s);
        crate::parser::safe::entries::mk_node_token(Name::from_obj(kind), start_pos, true, c, s)
            .into_obj()
    }

    /// `{}`'s `collectTokens` (`parseFirstMany._lam_1`): the identity.
    #[lean_obj::lean_export(
        "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.parseFirstMany._lam_1",
        boxed
    )]
    pub fn info_lam_1(x: &Obj) -> Obj {
        x.clone()
    }

    /// `{}`'s `collectKinds` (`parseFirstMany._lam_2`): the identity.
    #[lean_obj::lean_export(
        "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.parseFirstMany._lam_2",
        boxed
    )]
    pub fn info_lam_2(x: &Obj) -> Obj {
        x.clone()
    }

    /// `contentWith`'s `_lam_0`: inside a quotation, the antiquotation or the node; else the node.
    #[lean_obj::lean_export("Lean.Html.Syntax.contentWith._lam_0")]
    pub fn content_with_lam_0(
        kind: Obj,
        many: Obj,
        antiquot_fn: Obj,
        content_fn: Obj,
        c: Obj,
        s: Obj,
    ) -> Obj {
        let c = ParserContext::from_obj(c);
        let s = ParserState::from_obj(s);
        let quot_depth = c
            .to_parser_context_core()
            .to_cacheable_parser_context()
            .quot_depth()
            .clone();
        if Nat::small(0) < quot_depth {
            crate::parser::safe::basic::with_antiquot_fn(
                lean_obj::retype(antiquot_fn),
                lean_obj::retype(content_fn),
                lean_types::lean::parser::basic::OrElseOnAntiquotBehavior::from_repr(1),
                c,
                s,
            )
            .into_obj()
        } else {
            crate::parser::safe::basic::node_fn(Name::from_obj(kind), lean_obj::retype(many), c, s)
                .into_obj()
        }
    }
}

/// `Lean.Html.Syntax.TextCommentsView.getText v`: the text of the run, normalized, its character
/// references decoded.
#[lean_obj::lean_export("Lean.Html.Syntax.TextCommentsView.getText", boxed)]
pub fn get_text(m: &mut CoreM<'_>, v: &TextCommentsView) -> CoreResult<LString> {
    let mut acc = TextAcc::mk(LString::new(""), false, false);
    for tc in v.stxs().iter() {
        let SumView::Inl { val: t } = tc.view() else {
            continue;
        };
        // `withRef t <| acc.push t`.
        let t = t.clone();
        let r = Syntax::from_obj(t.clone().into_obj());
        acc = with_ref(m, r, |m| push(m, acc, t))?;
    }
    Ok(finish(acc))
}

/// `withRef ref x` in `CoreM`.
fn with_ref<T>(
    m: &mut CoreM<'_>,
    r: Syntax,
    x: impl FnOnce(&mut CoreM<'_>) -> CoreResult<T>,
) -> CoreResult<T> {
    use lean_types::lean::core_m::ContextApi as _;
    let r = slean_init::core_data::init::prelude::replace_ref(&r, m.ctx().r#ref());
    let ctx = m.ctx().clone().with_ref(r);
    m.with_ctx(&ctx, x)
}

/// `Lean.Html.Syntax.TextCommentsView.getSyntax v`: the run's nodes in a null node.
#[lean_obj::lean_export("Lean.Html.Syntax.TextCommentsView.getSyntax")]
pub fn get_syntax(v: TextCommentsView) -> Syntax {
    let args: Vec<Syntax> = v
        .stxs()
        .iter()
        .map(|tc: &Sum<TSyntax, TSyntax>| match tc.view() {
            SumView::Inl { val } | SumView::Inr { val } => Syntax::from_obj(val.clone().into_obj()),
            _ => unreachable!("Sum: two constructors"),
        })
        .collect();
    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(args))
}

// ## The views, monad-generic (plain Rust over the caller's `Monad` and `MonadError`
// dictionaries; `Elab.throwUnsupportedSyntax` through its `MonadExceptOf Exception`)

use crate::elab::html_elab::{arg, args, num_args};
use crate::elab::struct_inst::kind_is;
use lean_types::lean::data::html::syntax as hs;

/// The dictionaries a view runs over.
struct ViewM {
    d: crate::data::monad::Dict,
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
}

impl ViewM {
    fn new(
        inst_monad: lean_types::init::prelude::Monad<Obj>,
        inst_error: lean_types::lean::exception::MonadError<Obj>,
    ) -> ViewM {
        ViewM {
            d: crate::data::monad::Dict::new(&inst_monad),
            inst_monad,
            inst_error,
        }
    }

    fn pure(&self, v: impl Value) -> Obj {
        self.d.pure(v.into_obj())
    }

    /// `Elab.throwUnsupportedSyntax`.
    fn unsupported(&self) -> Obj {
        use lean_types::lean::exception::MonadErrorApi as _;
        crate::elab::exception::throw_unsupported_syntax(
            self.inst_error.to_monad_except_of().clone(),
        )
    }
}

fn tsyntax(stx: Syntax) -> TSyntax {
    TSyntax::from_obj(stx.into_obj())
}

fn interp_kind(is_many: bool) -> Name {
    html_kind(if is_many { "interpMany" } else { "interp" })
}

/// `viewNodeAtom`: the single atom of a token node.
fn view_node_atom(m: &ViewM, stx: &Syntax) -> Obj {
    use lean_types::init::prelude::SyntaxView;
    if let SyntaxView::Node { args, .. } = stx.view()
        && args.len() == 1
        && let SyntaxView::Atom { val, .. } = args.get(0).unwrap().view()
    {
        return m.pure(val.clone());
    }
    m.unsupported()
}

/// `Lean.Html.Syntax.Interp.view` (and its alias `InterpView.of`).
#[lean_obj::lean_export("Lean.Html.Syntax.Interp.view", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
pub fn interp_view(
    is_many: bool,
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: Obj,
) -> Obj {
    use lean_types::lean::data::html::syntax::InterpViewApi as _;
    let m = ViewM::new(inst_monad, inst_error);
    let stx = Syntax::from_obj(stx);
    if kind_is(&stx, &interp_kind(is_many)) {
        m.pure(hs::InterpView::mk(
            arg(&stx, 0),
            tsyntax(arg(&stx, 1)),
            arg(&stx, 2),
        ))
    } else {
        m.unsupported()
    }
}

/// `Lean.Html.Syntax.Comment.view`: the comment's text without `<!--` and `-->`.
#[lean_obj::lean_export("Lean.Html.Syntax.Comment.view", erased = [0], red_arg(x1, x2, x3))]
pub fn comment_view(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: TSyntax,
) -> Obj {
    use lean_types::init::prelude::SyntaxView;
    let m = ViewM::new(inst_monad, inst_error);
    let stx = Syntax::from_obj(stx.into_obj());
    if let SyntaxView::Node { args, .. } = stx.view()
        && args.len() == 1
        && let SyntaxView::Atom { val, .. } = args.get(0).unwrap().view()
    {
        // `s.drop 4 |>.dropEnd 3 |>.toString` (code points).
        let chars: Vec<char> = val.as_str().chars().skip(4).collect();
        let keep = chars.len().saturating_sub(3);
        return m.pure(LString::new(&chars[..keep].iter().collect::<String>()));
    }
    m.unsupported()
}

/// `Lean.Html.Syntax.TagName.view`.
#[lean_obj::lean_export("Lean.Html.Syntax.TagName.view", erased = [0], boxed)]
pub fn tag_name_view(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: &TSyntax,
) -> Obj {
    view_node_atom(
        &ViewM::new(inst_monad, inst_error),
        Syntax::cast_ref(stx.as_obj()),
    )
}

/// `Lean.Html.Syntax.AttrName.view`.
#[lean_obj::lean_export("Lean.Html.Syntax.AttrName.view", erased = [0], boxed)]
pub fn attr_name_view(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: &TSyntax,
) -> Obj {
    view_node_atom(
        &ViewM::new(inst_monad, inst_error),
        Syntax::cast_ref(stx.as_obj()),
    )
}

/// `Lean.Html.Syntax.AttrVal.view` (and its alias `AttrValView.of`).
#[lean_obj::lean_export("Lean.Html.Syntax.AttrVal.view", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn attr_val_view(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: &TSyntax,
) -> Obj {
    use lean_types::lean::data::html::syntax::AttrValViewApi as _;
    let m = ViewM::new(inst_monad, inst_error);
    let c = arg(Syntax::cast_ref(stx.as_obj()), 0);
    if kind_is(&c, &name(&["str"])) {
        m.pure(hs::AttrValView::str(tsyntax(c)))
    } else if kind_is(&c, &interp_kind(false)) {
        m.pure(hs::AttrValView::interp(c.into_obj()))
    } else {
        m.unsupported()
    }
}

/// `Lean.Html.Syntax.Attr.view` (and its alias `AttrView.of`).
#[lean_obj::lean_export("Lean.Html.Syntax.Attr.view", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn attr_view(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: &TSyntax,
) -> Obj {
    use lean_types::lean::data::html::syntax::{AttrViewApi as _, ValAttrViewApi as _};
    let m = ViewM::new(inst_monad, inst_error);
    let stx = Syntax::cast_ref(stx.as_obj());
    let c = arg(stx, 0);
    if kind_is(&c, &html_kind("attrName")) {
        let val_q = arg(stx, 1);
        if num_args(&val_q) == 0 {
            m.pure(hs::AttrView::bool(tsyntax(c)))
        } else {
            m.pure(hs::AttrView::val(hs::ValAttrView::mk(
                tsyntax(c),
                arg(&val_q, 0),
                tsyntax(arg(&val_q, 1)),
            )))
        }
    } else if kind_is(&c, &interp_kind(true)) {
        m.pure(hs::AttrView::interp(true, c.into_obj()))
    } else if kind_is(&c, &interp_kind(false)) {
        m.pure(hs::AttrView::interp(false, c.into_obj()))
    } else {
        m.unsupported()
    }
}

/// `Lean.Html.Syntax.Element.view` (and its alias `ElementView.of`): the start tag, and the
/// children and end tag of a non-self-closing element.
#[lean_obj::lean_export("Lean.Html.Syntax.Element.view", erased = [0], red_arg(x1, x2, x3))]
pub fn element_view(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: TSyntax,
) -> Obj {
    use lean_types::lean::data::html::syntax::{ElementViewApi as _, TagViewApi as _};
    let m = ViewM::new(inst_monad, inst_error);
    let stx = Syntax::from_obj(stx.into_obj());
    if !kind_is(&stx, &html_kind("element")) {
        return m.unsupported();
    }
    let attrs = LArray::from_vec(args(&arg(&stx, 2)).into_iter().map(tsyntax).collect());
    let start_tag = hs::TagView::mk(arg(&stx, 0), tsyntax(arg(&stx, 1)), attrs, arg(&stx, 3));
    if num_args(&stx) == 4 {
        return m.pure(hs::ElementView::mk(
            start_tag,
            lean_types::Option::none(),
            lean_types::Option::none(),
        ));
    }
    let end_tag = hs::TagView::mk(
        arg(&stx, 5),
        tsyntax(arg(&stx, 6)),
        LArray::new(),
        arg(&stx, 7),
    );
    m.pure(hs::ElementView::mk(
        start_tag,
        lean_types::Option::some(tsyntax(arg(&stx, 4))),
        lean_types::Option::some(end_tag),
    ))
}

/// `Lean.Html.Syntax.Content.view`: the content's items, runs of text and comments merged into
/// one item (pushed, possibly empty, before each element or interpolation).
#[lean_obj::lean_export("Lean.Html.Syntax.Content.view", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn content_view(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    c: &TSyntax,
) -> Obj {
    use lean_types::init::core::{Sum, SumApi as _};
    use lean_types::lean::data::html::syntax::{ContentItemViewApi as _, TextCommentsViewApi as _};
    let m = ViewM::new(inst_monad, inst_error);
    let items_stx: Vec<Syntax> = args(Syntax::cast_ref(c.as_obj()));
    type Tcs = Vec<Sum<TSyntax, TSyntax>>;
    // The loop, threading `items` and `tcs` through the monad at each `viewItem`; a
    // continuation's Lean values are its captures (the instances, the syntax and the items so
    // far; spec 003 FR13).
    fn go(
        m: &ViewM,
        stxs: LArray<Syntax>,
        mut i: usize,
        mut items: Vec<hs::ContentItemView>,
        mut tcs: Tcs,
    ) -> Obj {
        let tc = |tcs: &Tcs| {
            hs::ContentItemView::text_comments(hs::TextCommentsView::mk(LArray::from_vec(
                tcs.clone(),
            )))
        };
        while let Some(stx) = stxs.get(i).cloned() {
            if kind_is(&stx, &html_kind("text")) {
                tcs.push(Sum::inl(tsyntax(stx)));
            } else if kind_is(&stx, &html_kind("comment")) {
                tcs.push(Sum::inr(tsyntax(stx)));
            } else {
                items.push(tc(&tcs));
                let item = view_item(m, stx);
                let caps = vec![
                    m.inst_monad.clone().into_obj(),
                    m.inst_error.clone().into_obj(),
                    stxs.into_obj(),
                    LArray::from_vec(items).into_obj(),
                ];
                return m.d.bind_with(item, caps, move |c, item| {
                    let m = ViewM::new(
                        lean_obj::Value::from_obj(c[0].take()),
                        lean_obj::Value::from_obj(c[1].take()),
                    );
                    let mut items: Vec<hs::ContentItemView> =
                        LArray::<hs::ContentItemView>::cast_ref(&c[3])
                            .iter()
                            .cloned()
                            .collect();
                    items.push(hs::ContentItemView::from_obj(item));
                    go(&m, LArray::from_obj(c[2].take()), i + 1, items, Vec::new())
                });
            }
            i += 1;
        }
        if !tcs.is_empty() {
            items.push(tc(&tcs));
        }
        m.pure(LArray::from_vec(items))
    }
    go(&m, LArray::from_vec(items_stx), 0, Vec::new(), Vec::new())
}

/// `Content.view.viewItem stx`: an interpolation or an element, under `withRef stx`.
fn view_item(m: &ViewM, stx: Syntax) -> Obj {
    use lean_types::lean::data::html::syntax::ContentItemViewApi as _;
    use lean_types::lean::exception::MonadErrorApi as _;
    let x = if kind_is(&stx, &interp_kind(false)) {
        m.pure(hs::ContentItemView::interp(false, stx.clone().into_obj()))
    } else if kind_is(&stx, &interp_kind(true)) {
        m.pure(hs::ContentItemView::interp(true, stx.clone().into_obj()))
    } else if kind_is(&stx, &html_kind("element")) {
        m.pure(hs::ContentItemView::element(tsyntax(stx.clone())))
    } else {
        m.unsupported()
    };
    slean_init::core_data::init::prelude::with_ref(
        m.inst_monad.clone(),
        m.inst_error.to_monad_ref().clone(),
        stx,
        x,
    )
}

// The compiler's `_redArg` forms of the views without an automatic `red_arg` entry (raw objects).

/// `Lean.Html.Syntax.TagName.view._redArg`.
#[lean_obj::lean_export("Lean.Html.Syntax.TagName.view._redArg", boxed)]
pub fn tag_name_view_red_arg(inst_monad: Obj, inst_error: Obj, stx: &Obj) -> Obj {
    tag_name_view(
        Value::from_obj(inst_monad),
        Value::from_obj(inst_error),
        TSyntax::cast_ref(stx),
    )
}

/// `Lean.Html.Syntax.AttrName.view._redArg`.
#[lean_obj::lean_export("Lean.Html.Syntax.AttrName.view._redArg", boxed)]
pub fn attr_name_view_red_arg(inst_monad: Obj, inst_error: Obj, stx: &Obj) -> Obj {
    attr_name_view(
        Value::from_obj(inst_monad),
        Value::from_obj(inst_error),
        TSyntax::cast_ref(stx),
    )
}

/// `Lean.Html.Syntax.InterpView.of._redArg`.
#[lean_obj::lean_export("Lean.Html.Syntax.InterpView.of._redArg", boxed)]
pub fn interp_view_of_red_arg(is_many: u8, inst_monad: Obj, inst_error: Obj, stx: Obj) -> Obj {
    interp_view(
        is_many != 0,
        Value::from_obj(inst_monad),
        Value::from_obj(inst_error),
        stx,
    )
}

/// `Lean.Html.Syntax.AttrValView.of._redArg`.
#[lean_obj::lean_export("Lean.Html.Syntax.AttrValView.of._redArg", boxed)]
pub fn attr_val_view_of_red_arg(inst_monad: Obj, inst_error: Obj, stx: &Obj) -> Obj {
    attr_val_view(
        Value::from_obj(inst_monad),
        Value::from_obj(inst_error),
        TSyntax::cast_ref(stx),
    )
}

/// `Lean.Html.Syntax.AttrView.of._redArg`.
#[lean_obj::lean_export("Lean.Html.Syntax.AttrView.of._redArg", boxed)]
pub fn attr_view_of_red_arg(inst_monad: Obj, inst_error: Obj, stx: &Obj) -> Obj {
    attr_view(
        Value::from_obj(inst_monad),
        Value::from_obj(inst_error),
        TSyntax::cast_ref(stx),
    )
}

/// `Lean.Html.Syntax.ElementView.of._redArg`.
#[lean_obj::lean_export("Lean.Html.Syntax.ElementView.of._redArg")]
pub fn element_view_of_red_arg(inst_monad: Obj, inst_error: Obj, stx: Obj) -> Obj {
    element_view(
        Value::from_obj(inst_monad),
        Value::from_obj(inst_error),
        TSyntax::from_obj(stx),
    )
}

/// `Lean.Html.Syntax.InterpView.of`: `@Interp.view`.
#[lean_obj::lean_export("Lean.Html.Syntax.InterpView.of", erased = [0], boxed)]
pub fn interp_view_of(
    is_many: bool,
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: Obj,
) -> Obj {
    interp_view(is_many, inst_monad, inst_error, stx)
}

/// `Lean.Html.Syntax.AttrValView.of`: `@AttrVal.view`.
#[lean_obj::lean_export("Lean.Html.Syntax.AttrValView.of", erased = [0], boxed)]
pub fn attr_val_view_of(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: &TSyntax,
) -> Obj {
    attr_val_view(inst_monad, inst_error, stx)
}

/// `Lean.Html.Syntax.AttrView.of`: `@Attr.view`.
#[lean_obj::lean_export("Lean.Html.Syntax.AttrView.of", erased = [0], boxed)]
pub fn attr_view_of(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: &TSyntax,
) -> Obj {
    attr_view(inst_monad, inst_error, stx)
}

/// `Lean.Html.Syntax.ElementView.of`: `@Element.view`.
#[lean_obj::lean_export("Lean.Html.Syntax.ElementView.of", erased = [0])]
pub fn element_view_of(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    stx: TSyntax,
) -> Obj {
    element_view(inst_monad, inst_error, stx)
}

/// `tagName`'s first-character predicate, `Char.isAlpha` (the closure the compiled code builds,
/// `tagName._lam_0`): an ASCII letter.
#[lean_obj::lean_export("Lean.Html.Syntax.tagName._lam_0", boxed)]
pub fn tag_name_first_char(c: u32) -> u8 {
    char::from_u32(c).is_some_and(|c| c.is_ascii_alphabetic()) as u8
}

lean_obj::import! {
    pap fn is_text_char_pap() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___boxed" / 1;
    /// `Lean.Parser.takeWhile1Fn p errorMsg c s` (every argument owned).
    fn take_while1_fn(p: Obj, msg: Obj, c: Obj, s: Obj) -> Obj = "l_Lean_Parser_takeWhile1Fn";
}

/// `text`'s parser function (Html/Syntax.lean:217, `text._lam_2`, over `decl_name%`): one or more
/// text characters (`takeWhile1Fn isTextChar "expected HTML text"`), then a token node of the kind
/// from the start position, trailing whitespace excluded.
#[lean_obj::lean_export("Lean.Html.Syntax.text._lam_2")]
pub fn text_fn(kind: Obj, c: Obj, s: Obj) -> Obj {
    use lean_types::lean::parser::types::{ParserState, ParserStateApi as _};
    let start = ParserState::cast_ref(&s).pos().clone();
    let s = take_while1_fn(
        is_text_char_pap().into_obj(),
        LString::new("expected HTML text").into_obj(),
        c.clone(),
        s,
    );
    crate::parser::safe::entries::mk_node_token(
        Value::from_obj(kind),
        start,
        false,
        Value::from_obj(c),
        Value::from_obj(s),
    )
    .into_obj()
}

/// The formatters of the parsers whose formatter is `Formatter.visitAtom` of their kind
/// (Html/Syntax.lean: `parseFirstMany.formatter`'s `tagName` and `attrName`, `text.formatter`,
/// `comment.formatter`), symbols compiled code outside Lean core calls (the oracle's no-Rust-code
/// list, Dec 12). Ported by elaborator core.
pub mod formatters {
    use lean_types::lean::exception::Exception;
    use lean_types::monad::FormatterM;

    fn html_kind(last: &str) -> lean_types::init::prelude::Name {
        use lean_types::init::prelude::{Name, NameApi as _};
        Name::str(lean_name!("Lean.Html.Syntax"), lean_obj::LString::new(last))
    }

    /// `tagName.formatter`: `Formatter.visitAtom `Lean.Html.Syntax.tagName`.
    #[lean_obj::lean_export("Lean.Html.Syntax.tagName.formatter", boxed, types(ret = "()"))]
    pub fn tag_name_formatter(m: &mut FormatterM<'_>) -> Result<lean_obj::Obj, Exception> {
        crate::pp::entries::visit_atom(m, html_kind("tagName"))
    }

    /// `attrName.formatter`: `Formatter.visitAtom `Lean.Html.Syntax.attrName`.
    #[lean_obj::lean_export("Lean.Html.Syntax.attrName.formatter", boxed, types(ret = "()"))]
    pub fn attr_name_formatter(m: &mut FormatterM<'_>) -> Result<lean_obj::Obj, Exception> {
        crate::pp::entries::visit_atom(m, html_kind("attrName"))
    }

    /// `text.formatter` (Html/Syntax.lean:232): `Formatter.visitAtom textKind`.
    #[lean_obj::lean_export("Lean.Html.Syntax.text.formatter", boxed, types(ret = "()"))]
    pub fn text_formatter(m: &mut FormatterM<'_>) -> Result<lean_obj::Obj, Exception> {
        crate::pp::entries::visit_atom(m, html_kind("text"))
    }

    /// `comment.formatter` (Html/Syntax.lean:332): `Formatter.visitAtom commentKind`.
    #[lean_obj::lean_export("Lean.Html.Syntax.comment.formatter", boxed, types(ret = "()"))]
    pub fn comment_formatter(m: &mut FormatterM<'_>) -> Result<lean_obj::Obj, Exception> {
        crate::pp::entries::visit_atom(m, html_kind("comment"))
    }
}

/// The formatters and parenthesizers `run_parser_attribute_hooks` builds from the parsers'
/// combinators (Html/Syntax.lean: `interpWith` and its `interp`/`interpMany`, `attrVal`, `attr`,
/// `elementWith`), as the compiled closed terms compose them: each combinator its formatter's
/// (parenthesizer's) boxed closure, the node through `node.formatter` (`node.parenthesizer`).
/// The compiled code's own lambdas are the closures of what they call: `elementWith.formatter`'s
/// is `pushLine` (`ppSpace.formatter`'s body), `attr.parenthesizer`'s is `visitToken`
/// (`attrName`'s parenthesizer) and `interpWith.parenthesizer`'s are `symbolNoAntiquot.parenthesizer
/// sym`.
/// Ported by elaborator core.
pub mod combinator_formatters {
    use lean_obj::closure::Closure;
    use lean_obj::{LString, Obj, Value};
    use lean_types::lean::exception::Exception;
    use lean_types::monad::{FormatterM, ParenthesizerM};

    type R = Result<Obj, Exception>;

    fn html_kind(last: &str) -> lean_types::init::prelude::Name {
        use lean_types::init::prelude::{Name, NameApi as _};
        Name::str(lean_name!("Lean.Html.Syntax"), lean_obj::LString::new(last))
    }

    fn s(x: &str) -> Obj {
        LString::new(x).into_obj()
    }

    /// A list of strings (`rawSymbol`'s `expected`).
    fn strs(xs: &[&str]) -> Obj {
        xs.iter().rev().fold(Obj::boxed(0), |tl, x| {
            Obj::new_ctor(1, [s(x), tl], 0).finish()
        })
    }

    lean_obj::import! {
        pap fn andthen_f(p: Obj, q: Obj) -> Closure = "l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed" / 7;
        pap fn orelse_f(p: Obj, q: Obj) -> Closure = "l_Lean_PrettyPrinter_Formatter_orelse_formatter___boxed" / 7;
        pap fn raw_symbol_f(sym: Obj, trailing_ws: Obj, expected: Obj) -> Closure = "l_Lean_Html_Syntax_rawSymbol_formatter___boxed" / 8;
        pap fn term_parser_f(prec: Obj) -> Closure = "l_Lean_Parser_termParser_formatter___boxed" / 6;
        pap fn many_f(p: Obj) -> Closure = "l_Lean_Parser_many_formatter___boxed" / 6;
        pap fn optional_f(p: Obj) -> Closure = "l_Lean_Parser_optional_formatter___boxed" / 6;
        pap fn str_lit_f() -> Closure = "l_Lean_Parser_strLit_formatter___boxed" / 5;
        /// `pushLine`, `ppSpace.formatter`'s body (the compiled `elementWith.formatter._lam_0`).
        pap fn push_line_f() -> Closure = "l_Lean_PrettyPrinter_Formatter_pushLine___boxed" / 5;
        pap fn interp_f(trailing_ws: Obj) -> Closure = "l_Lean_Html_Syntax_interp_formatter___boxed" / 6;
        pap fn interp_many_f(trailing_ws: Obj) -> Closure = "l_Lean_Html_Syntax_interpMany_formatter___boxed" / 6;
        pap fn tag_name_f() -> Closure = "l_Lean_Html_Syntax_tagName_formatter___boxed" / 5;
        pap fn attr_name_f() -> Closure = "l_Lean_Html_Syntax_attrName_formatter___boxed" / 5;
        pap fn attr_val_f() -> Closure = "l_Lean_Html_Syntax_attrVal_formatter___boxed" / 5;
        pap fn attr_f() -> Closure = "l_Lean_Html_Syntax_attr_formatter___boxed" / 5;

        pap fn andthen_p(p: Obj, q: Obj) -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed" / 7;
        pap fn orelse_p(p: Obj, q: Obj) -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_orelse_parenthesizer___boxed" / 7;
        pap fn symbol_p(sym: Obj) -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_symbolNoAntiquot_parenthesizer___boxed" / 6;
        pap fn visit_token_p() -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_visitToken___boxed" / 5;
        pap fn term_parser_p(prec: Obj) -> Closure = "l_Lean_Parser_termParser_parenthesizer___boxed" / 6;
        pap fn many_p(p: Obj) -> Closure = "l_Lean_Parser_many_parenthesizer___boxed" / 6;
        pap fn optional_p(p: Obj) -> Closure = "l_Lean_Parser_optional_parenthesizer___boxed" / 6;
        pap fn str_lit_p() -> Closure = "l_Lean_Parser_strLit_parenthesizer___boxed" / 5;
        pap fn pp_space_p() -> Closure = "l_Lean_Parser_ppSpace_parenthesizer___boxed" / 5;
        pap fn interp_p(trailing_ws: Obj) -> Closure = "l_Lean_Html_Syntax_interp_parenthesizer___boxed" / 6;
        pap fn interp_many_p(trailing_ws: Obj) -> Closure = "l_Lean_Html_Syntax_interpMany_parenthesizer___boxed" / 6;
        pap fn attr_val_p() -> Closure = "l_Lean_Html_Syntax_attrVal_parenthesizer___boxed" / 5;
        pap fn attr_p() -> Closure = "l_Lean_Html_Syntax_attr_parenthesizer___boxed" / 5;
    }

    fn o(c: Closure) -> Obj {
        c.into_obj()
    }

    fn node_f(m: &mut FormatterM<'_>, k: &str, p: Obj) -> R {
        crate::pp::entries::node_formatter(m, html_kind(k), p)
    }

    fn node_p(m: &mut ParenthesizerM<'_>, k: &str, p: Obj) -> R {
        crate::pp::paren_entries::node_parenthesizer(m, html_kind(k), p)
    }

    /// `interpWith.formatter kind openSym trailingWs`: `node kind (rawSymbol openSym true
    /// ["'openSym'"] >> termParser 0 >> rawSymbol "}" trailingWs ["'}'"])`.
    #[lean_obj::lean_export("Lean.Html.Syntax.interpWith.formatter", boxed, types(ret = "()"))]
    pub fn interp_with_formatter(
        m: &mut FormatterM<'_>,
        kind: lean_types::init::prelude::Name,
        open_sym: LString,
        trailing_ws: bool,
    ) -> R {
        let open = open_sym.as_str().to_owned();
        let p_open = raw_symbol_f(s(&open), Obj::boxed(1), strs(&[&format!("'{open}'")]));
        let p_close = raw_symbol_f(s("}"), Obj::boxed(trailing_ws as usize), strs(&["'}'"]));
        let body = andthen_f(
            o(p_open),
            o(andthen_f(o(term_parser_f(Obj::boxed(0))), o(p_close))),
        );
        crate::pp::entries::node_formatter(m, kind, o(body))
    }

    /// `interp.formatter trailingWs`: `interpWith.formatter interpKind "{" trailingWs`.
    #[lean_obj::lean_export("Lean.Html.Syntax.interp.formatter", boxed, types(ret = "()"))]
    pub fn interp_formatter(m: &mut FormatterM<'_>, trailing_ws: bool) -> R {
        interp_with_formatter(m, html_kind("interp"), LString::new("{"), trailing_ws)
    }

    /// `interpMany.formatter trailingWs`: `interpWith.formatter interpManyKind "{..." trailingWs`.
    #[lean_obj::lean_export("Lean.Html.Syntax.interpMany.formatter", boxed, types(ret = "()"))]
    pub fn interp_many_formatter(m: &mut FormatterM<'_>, trailing_ws: bool) -> R {
        interp_with_formatter(
            m,
            html_kind("interpMany"),
            LString::new("{..."),
            trailing_ws,
        )
    }

    /// `interpWith.parenthesizer kind openSym` (`_redArg`, `trailingWs` unused):
    /// `node kind (symbolNoAntiquot openSym >> termParser 0 >> symbolNoAntiquot "}")`.
    #[lean_obj::lean_export("Lean.Html.Syntax.interpWith.parenthesizer", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn interp_with_parenthesizer(
        m: &mut ParenthesizerM<'_>,
        kind: lean_types::init::prelude::Name,
        open_sym: LString,
        _trailing_ws: bool,
    ) -> R {
        let body = andthen_p(
            o(symbol_p(open_sym.into_obj())),
            o(andthen_p(
                o(term_parser_p(Obj::boxed(0))),
                o(symbol_p(s("}"))),
            )),
        );
        crate::pp::paren_entries::node_parenthesizer(m, kind, o(body))
    }

    /// `interp.parenthesizer trailingWs` (unused).
    #[lean_obj::lean_export("Lean.Html.Syntax.interp.parenthesizer", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn interp_parenthesizer(m: &mut ParenthesizerM<'_>, trailing_ws: bool) -> R {
        interp_with_parenthesizer(m, html_kind("interp"), LString::new("{"), trailing_ws)
    }

    /// `interpMany.parenthesizer trailingWs` (unused).
    #[lean_obj::lean_export("Lean.Html.Syntax.interpMany.parenthesizer", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn interp_many_parenthesizer(m: &mut ParenthesizerM<'_>, trailing_ws: bool) -> R {
        interp_with_parenthesizer(
            m,
            html_kind("interpMany"),
            LString::new("{..."),
            trailing_ws,
        )
    }

    /// `attrVal.formatter`: `node attrValKind (strLit <|> interp (trailingWs := true))`.
    #[lean_obj::lean_export("Lean.Html.Syntax.attrVal.formatter", boxed, types(ret = "()"))]
    pub fn attr_val_formatter(m: &mut FormatterM<'_>) -> R {
        let body = orelse_f(o(str_lit_f()), o(interp_f(Obj::boxed(1))));
        node_f(m, "attrVal", o(body))
    }

    /// `attrVal.parenthesizer`.
    #[lean_obj::lean_export("Lean.Html.Syntax.attrVal.parenthesizer", boxed, types(ret = "()"))]
    pub fn attr_val_parenthesizer(m: &mut ParenthesizerM<'_>) -> R {
        let body = orelse_p(o(str_lit_p()), o(interp_p(Obj::boxed(1))));
        node_p(m, "attrVal", o(body))
    }

    /// `attr.formatter`: `node attrKind ((attrName >> optional (rawSymbol "=" true ["'='"] >>
    /// attrVal)) <|> interpMany true <|> interp true)`.
    #[lean_obj::lean_export("Lean.Html.Syntax.attr.formatter", boxed, types(ret = "()"))]
    pub fn attr_formatter(m: &mut FormatterM<'_>) -> R {
        let eq = raw_symbol_f(s("="), Obj::boxed(1), strs(&["'='"]));
        let named = andthen_f(
            o(attr_name_f()),
            o(optional_f(o(andthen_f(o(eq), o(attr_val_f()))))),
        );
        let interps = orelse_f(o(interp_many_f(Obj::boxed(1))), o(interp_f(Obj::boxed(1))));
        node_f(m, "attr", o(orelse_f(o(named), o(interps))))
    }

    /// `attr.parenthesizer`.
    #[lean_obj::lean_export("Lean.Html.Syntax.attr.parenthesizer", boxed, types(ret = "()"))]
    pub fn attr_parenthesizer(m: &mut ParenthesizerM<'_>) -> R {
        let named = andthen_p(
            o(visit_token_p()),
            o(optional_p(o(andthen_p(
                o(symbol_p(s("="))),
                o(attr_val_p()),
            )))),
        );
        let interps = orelse_p(o(interp_many_p(Obj::boxed(1))), o(interp_p(Obj::boxed(1))));
        node_p(m, "attr", o(orelse_p(o(named), o(interps))))
    }

    /// `elementWith.formatter content`: `node elementKind (rawSymbol "<" >> tagName >> many
    /// (ppSpace >> attr) >> (rawSymbol "/>" expected <|> (rawSymbol ">" expected >> content >>
    /// rawSymbol "</" >> tagName >> rawSymbol ">")))`, `expected` = `["attribute", "'/>'",
    /// "'>'"]`.
    #[lean_obj::lean_export("Lean.Html.Syntax.elementWith.formatter", boxed, types(ret = "()"))]
    pub fn element_with_formatter(m: &mut FormatterM<'_>, content: Obj) -> R {
        let expected = || strs(&["attribute", "'/>'", "'>'"]);
        let lt = raw_symbol_f(s("<"), Obj::boxed(0), strs(&["'<'"]));
        let attrs = many_f(o(andthen_f(o(push_line_f()), o(attr_f()))));
        let self_close = raw_symbol_f(s("/>"), Obj::boxed(0), expected());
        let gt = raw_symbol_f(s(">"), Obj::boxed(0), expected());
        let end_lt = raw_symbol_f(s("</"), Obj::boxed(0), strs(&["'</'"]));
        let end_gt = raw_symbol_f(s(">"), Obj::boxed(0), strs(&["'>'"]));
        let end_tag = andthen_f(o(end_lt), o(andthen_f(o(tag_name_f()), o(end_gt))));
        let open_close = andthen_f(o(gt), o(andthen_f(content, o(end_tag))));
        let rest = orelse_f(o(self_close), o(open_close));
        let body = andthen_f(
            o(lt),
            o(andthen_f(o(tag_name_f()), o(andthen_f(o(attrs), o(rest))))),
        );
        node_f(m, "element", o(body))
    }

    /// `elementWith.parenthesizer content`.
    #[lean_obj::lean_export("Lean.Html.Syntax.elementWith.parenthesizer", boxed, types(ret = "()"))]
    pub fn element_with_parenthesizer(m: &mut ParenthesizerM<'_>, content: Obj) -> R {
        let attrs = many_p(o(andthen_p(o(pp_space_p()), o(attr_p()))));
        let end_tag = andthen_p(
            o(symbol_p(s("</"))),
            o(andthen_p(o(visit_token_p()), o(symbol_p(s(">"))))),
        );
        let open_close = andthen_p(o(symbol_p(s(">"))), o(andthen_p(content, o(end_tag))));
        let rest = orelse_p(o(symbol_p(s("/>"))), o(open_close));
        let body = andthen_p(
            o(symbol_p(s("<"))),
            o(andthen_p(
                o(visit_token_p()),
                o(andthen_p(o(attrs), o(rest))),
            )),
        );
        node_p(m, "element", o(body))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_html_syntax_contentwith(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Html_Syntax_contentWith";
        fn f_l_lean_html_syntax_elementwith(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Html_Syntax_elementWith";
        fn f_l_lean_html_syntax_interp(a0: u8) -> lean_obj::Obj = "l_Lean_Html_Syntax_interp";
        fn f_l_lean_html_syntax_interpmany(a0: u8) -> lean_obj::Obj = "l_Lean_Html_Syntax_interpMany";
        fn f_l_lean_html_syntax_rawsymbol(a0: lean_obj::Obj, a1: u8, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Html_Syntax_rawSymbol";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_parser_andthen(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_andthen";
        fn f_l_lean_parser_leadingnode(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_leadingNode";
        fn f_l_lean_parser_mkantiquot(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: u8, a3: u8) -> lean_obj::Obj = "l_Lean_Parser_mkAntiquot";
        fn f_l_lean_parser_node(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_node";
        fn f_l_lean_parser_nodeinfo(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_nodeInfo";
        fn f_l_lean_parser_optional(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_optional";
        fn f_l_lean_parser_orelse(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_orelse";
        fn f_l_lean_parser_symbol(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_symbol";
        fn f_l_lean_parser_withantiquot(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_withAntiquot";
        fn f_l_lean_parser_withcache(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_withCache";
        fn f_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany";
        pap fn p_l_lean_html_syntax_tagname_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_tagName___lam__0___boxed" / 1;
        pap fn p_l_lean_html_syntax_text_lam_2_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_text___lam__2" / 3;
        pap fn p_l_lean_parser_nodefn_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_nodeFn" / 4;
        pap fn p_l_lean_parser_rawfn_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_rawFn___boxed" / 4;
        pap fn p_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamechar_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___boxed" / 1;
        pap fn p_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamefirstchar_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameFirstChar___boxed" / 1;
        pap fn p_l_private_lean_data_html_syntax_0_lean_html_syntax_commentfn_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___boxed" / 2;
        pap fn p_l_private_lean_data_html_syntax_0_lean_html_syntax_contentitemfn_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn" / 2;
        pap fn p_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany_lam_1_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1___boxed" / 1;
        pap fn p_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany_lam_2_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2___boxed" / 1;
        pap fn p_l_private_lean_data_html_syntax_0_lean_html_syntax_tagname_istagnamechar_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___boxed" / 1;
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_STRLIT: lean_obj::Obj = "l_Lean_Parser_strLit";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.attr", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_attr "Lean.Html.Syntax.attr" = {
        let v655_x_1 = c_l_lean_html_syntax_attrval_closed_0();
        let v654_x_1 = 1u8;
        let v655_x_2 = f_l_lean_html_syntax_interpmany(v654_x_1);
        let v656_x_1 = f_l_lean_parser_orelse(v655_x_2.clone(), v655_x_1.clone());
        let v651_x_1 = c_l_lean_html_syntax_attrval();
        let v661_x_1 = boxed(0);
        let v661_x_2 = s("'='");
        let v650_x_1 = ctor(1, [v661_x_2.clone(), v661_x_1.clone()], 0).finish();
        let v650_x_2 = 1u8;
        let v650_x_3 = s("=");
        let v651_x_2 = f_l_lean_html_syntax_rawsymbol(v650_x_3.clone(), v650_x_2, v650_x_1.clone());
        let v652_x_1 = f_l_lean_parser_andthen(v651_x_2.clone(), v651_x_1.clone());
        let v653_x_1 = f_l_lean_parser_optional(v652_x_1.clone());
        let v653_x_2 = c_l_lean_html_syntax_attrname();
        let v656_x_2 = f_l_lean_parser_andthen(v653_x_2.clone(), v653_x_1.clone());
        let v657_x_1 = f_l_lean_parser_orelse(v656_x_2.clone(), v656_x_1.clone());
        let v657_x_2 = c_l_lean_html_syntax_attr_formatter_closed_1();
        f_l_lean_parser_node(v657_x_2.clone(), v657_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_attr_formatter_closed_1 "Lean.Html.Syntax.attr.formatter._closed_1" = {
        let x_1 = s("attr");
        let x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.attrKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_attrkind "Lean.Html.Syntax.attrKind" = { c_l_lean_html_syntax_attr_formatter_closed_1() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.attrName", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_attrname "Lean.Html.Syntax.attrName" = {
        let v665_x_1 = obj(p_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamechar_boxed_0());
        let v665_x_2 = obj(p_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamefirstchar_boxed_0());
        let v665_x_3 = s("attribute name");
        let v665_x_4 = c_l_lean_html_syntax_attrname_formatter_closed_1();
        f_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany(v665_x_4.clone(), v665_x_3.clone(), v665_x_2.clone(), v665_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_attrname_formatter_closed_1 "Lean.Html.Syntax.attrName.formatter._closed_1" = {
        let x_1 = s("attrName");
        let x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.attrNameKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_attrnamekind "Lean.Html.Syntax.attrNameKind" = { c_l_lean_html_syntax_attrname_formatter_closed_1() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.attrVal", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_attrval "Lean.Html.Syntax.attrVal" = {
        let v667_x_1 = c_l_lean_html_syntax_attrval_closed_0();
        let v667_x_2 = G_L_LEAN_PARSER_STRLIT.get().clone();
        let v668_x_1 = f_l_lean_parser_orelse(v667_x_2.clone(), v667_x_1.clone());
        let v668_x_2 = c_l_lean_html_syntax_attrval_formatter_closed_1();
        f_l_lean_parser_node(v668_x_2.clone(), v668_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_attrval_closed_0 "Lean.Html.Syntax.attrVal._closed_0" = { let x_1 = 1u8; f_l_lean_html_syntax_interp(x_1) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_attrval_formatter_closed_1 "Lean.Html.Syntax.attrVal.formatter._closed_1" = {
        let x_1 = s("attrVal");
        let x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.attrValKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_attrvalkind "Lean.Html.Syntax.attrValKind" = { c_l_lean_html_syntax_attrval_formatter_closed_1() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.comment", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_comment "Lean.Html.Syntax.comment" = {
        let v672_x_1 = 0u8;
        let v672_x_2 = obj(p_l_private_lean_data_html_syntax_0_lean_html_syntax_commentfn_boxed_0());
        let v672_x_3 = boxed(v672_x_1 as usize);
        let v673_x_1 = obj(p_l_lean_parser_rawfn_boxed_2(v672_x_2.clone(), v672_x_3.clone()));
        let v673_x_2 = c_l_lean_html_syntax_comment_closed_1();
        let v674_x_1 = obj(p_l_lean_parser_nodefn_2(v673_x_2.clone(), v673_x_1.clone()));
        let v671_x_1 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany_closed_2();
        let v671_x_2 = c_l_lean_html_syntax_comment_closed_1();
        let v674_x_2 = f_l_lean_parser_nodeinfo(v671_x_2.clone(), v671_x_1.clone());
        ctor(0, [v674_x_2.clone(), v674_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_comment_closed_1 "Lean.Html.Syntax.comment._closed_1" = {
        let x_1 = s("comment");
        let x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.commentKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_commentkind "Lean.Html.Syntax.commentKind" = { c_l_lean_html_syntax_comment_closed_1() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.content", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_content "Lean.Html.Syntax.content" = {
        let v676_x_1 = obj(p_l_private_lean_data_html_syntax_0_lean_html_syntax_contentitemfn_0());
        f_l_lean_html_syntax_contentwith(v676_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.contentKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_contentkind "Lean.Html.Syntax.contentKind" = {
        let v678_x_1 = s("content");
        let v678_x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let v678_x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let v678_x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(v678_x_4.clone(), v678_x_3.clone(), v678_x_2.clone(), v678_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.element", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_element "Lean.Html.Syntax.element" = { let v679_x_1 = c_l_lean_html_syntax_content(); f_l_lean_html_syntax_elementwith(v679_x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.elementKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_elementkind "Lean.Html.Syntax.elementKind" = {
        let v681_x_1 = s("element");
        let v681_x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let v681_x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let v681_x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(v681_x_4.clone(), v681_x_3.clone(), v681_x_2.clone(), v681_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.html%", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_html_x25 "Lean.Html.Syntax.«html%»" = {
        let v691_x_1 = s("}");
        let v692_x_1 = f_l_lean_parser_symbol(v691_x_1.clone());
        let v692_x_2 = c_l_lean_html_syntax_content();
        let v693_x_1 = f_l_lean_parser_andthen(v692_x_2.clone(), v692_x_1.clone());
        let v689_x_1 = boxed(0);
        let v689_x_2 = s("'{'");
        let v690_x_1 = ctor(1, [v689_x_2.clone(), v689_x_1.clone()], 0).finish();
        let v690_x_2 = 0u8;
        let v690_x_3 = s("{");
        let v693_x_2 = f_l_lean_html_syntax_rawsymbol(v690_x_3.clone(), v690_x_2, v690_x_1.clone());
        let v682_x_1 = f_l_lean_parser_andthen(v693_x_2.clone(), v693_x_1.clone());
        let v687_x_1 = c_l_lean_html_syntax_html_x25_closed_0();
        let v682_x_2 = f_l_lean_parser_symbol(v687_x_1.clone());
        let v683_x_1 = f_l_lean_parser_andthen(v682_x_2.clone(), v682_x_1.clone());
        let v683_x_2 = nat(1024);
        let v683_x_3 = c_l_lean_html_syntax_html_x25_closed_1();
        let v684_x_1 = f_l_lean_parser_leadingnode(v683_x_3.clone(), v683_x_2.clone(), v683_x_1.clone());
        let v686_x_1 = 0u8;
        let v686_x_2 = 1u8;
        let v686_x_3 = c_l_lean_html_syntax_html_x25_closed_1();
        let v686_x_4 = c_l_lean_html_syntax_html_x25_closed_0();
        let v684_x_2 = f_l_lean_parser_mkantiquot(v686_x_4.clone(), v686_x_3.clone(), v686_x_2, v686_x_1);
        let v685_x_1 = f_l_lean_parser_withantiquot(v684_x_2.clone(), v684_x_1.clone());
        let v685_x_2 = c_l_lean_html_syntax_html_x25_closed_1();
        f_l_lean_parser_withcache(v685_x_2.clone(), v685_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_html_x25_closed_0 "Lean.Html.Syntax.«html%»._closed_0" = { s("html%") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_html_x25_closed_1 "Lean.Html.Syntax.«html%»._closed_1" = {
        let x_1 = c_l_lean_html_syntax_html_x25_closed_0();
        let x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_interp_formatter_closed_0 "Lean.Html.Syntax.interp.formatter._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_interp_formatter_closed_1 "Lean.Html.Syntax.interp.formatter._closed_1" = { s("Html") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_interp_formatter_closed_2 "Lean.Html.Syntax.interp.formatter._closed_2" = { s("Syntax") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.tagName", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_tagname "Lean.Html.Syntax.tagName" = {
        let v699_x_1 = obj(p_l_private_lean_data_html_syntax_0_lean_html_syntax_tagname_istagnamechar_boxed_0());
        let v699_x_2 = obj(p_l_lean_html_syntax_tagname_lam_0_boxed_0());
        let v699_x_3 = s("tag name");
        let v699_x_4 = c_l_lean_html_syntax_tagname_formatter_closed_1();
        f_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany(v699_x_4.clone(), v699_x_3.clone(), v699_x_2.clone(), v699_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_tagname_formatter_closed_1 "Lean.Html.Syntax.tagName.formatter._closed_1" = {
        let x_1 = s("tagName");
        let x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.tagNameKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_tagnamekind "Lean.Html.Syntax.tagNameKind" = { c_l_lean_html_syntax_tagname_formatter_closed_1() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.text", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_text "Lean.Html.Syntax.text" = {
        let v702_x_1 = c_l_lean_html_syntax_text_closed_1();
        let v704_x_1 = obj(p_l_lean_html_syntax_text_lam_2_1(v702_x_1.clone()));
        let v703_x_1 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany_closed_2();
        let v703_x_2 = c_l_lean_html_syntax_text_closed_1();
        let v704_x_2 = f_l_lean_parser_nodeinfo(v703_x_2.clone(), v703_x_1.clone());
        ctor(0, [v704_x_2.clone(), v704_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_text_closed_1 "Lean.Html.Syntax.text._closed_1" = {
        let x_1 = s("text");
        let x_2 = c_l_lean_html_syntax_interp_formatter_closed_2();
        let x_3 = c_l_lean_html_syntax_interp_formatter_closed_1();
        let x_4 = c_l_lean_html_syntax_interp_formatter_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.Syntax.textKind", module = "Lean.Data.Html.Syntax")] pub c_l_lean_html_syntax_textkind "Lean.Html.Syntax.textKind" = { c_l_lean_html_syntax_text_closed_1() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_0._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamechar_closed_0_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_0._boxed_const_1" = {
        let x_1 = 61u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_3._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamechar_closed_3_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_3._boxed_const_1" = {
        let x_1 = 39u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_4._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamechar_closed_4_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_4._boxed_const_1" = {
        let x_1 = 34u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_5._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_attrname_isattrnamechar_closed_5_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.attrName.isAttrNameChar._closed_5._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany_closed_2 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.parseFirstMany._closed_2" = {
        let x_1 = boxed(1);
        let x_2 = obj(p_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany_lam_2_boxed_0());
        let x_3 = obj(p_l_private_lean_data_html_syntax_0_lean_html_syntax_parsefirstmany_lam_1_boxed_0());
        ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.tagName.isTagNameChar._closed_0._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_tagname_istagnamechar_closed_0_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.tagName.isTagNameChar._closed_0._boxed_const_1" = {
        let x_1 = 62u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.tagName.isTagNameChar._closed_1._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_tagname_istagnamechar_closed_1_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.tagName.isTagNameChar._closed_1._boxed_const_1" = {
        let x_1 = 47u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.text.isTextChar._closed_1._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_text_istextchar_closed_1_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.text.isTextChar._closed_1._boxed_const_1" = {
        let x_1 = 60u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.text.isTextChar._closed_2._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_text_istextchar_closed_2_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.text.isTextChar._closed_2._boxed_const_1" = {
        let x_1 = 125u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.text.isTextChar._closed_3._boxed_const_1", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_text_istextchar_closed_3_boxed_const_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.text.isTextChar._closed_3._boxed_const_1" = {
        let x_1 = 123u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected", module = "Lean.Data.Html.Syntax")] pub c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected" = {
        let x_1 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_0 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected._closed_0" = {
        let x_1 = s("attribute");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_1 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected._closed_1" = {
        let x_1 = s("'/>'");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_2 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected._closed_2" = {
        let x_1 = s("'>'");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_3 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected._closed_3" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_2();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_4 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected._closed_4" = {
        let x_1 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_3();
        let x_2 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_1();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_5 "_private.Lean.Data.Html.Syntax.0.Lean.Html.Syntax.elementWith.expected._closed_5" = {
        let x_1 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_4();
        let x_2 = c_l_private_lean_data_html_syntax_0_lean_html_syntax_elementwith_expected_closed_0();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "html_syntax/derived.rs"]
pub mod derived;
