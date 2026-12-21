//! Port of the Verso quotation grammar of Lean v4.36.0's `src/Lean/DocString/Syntax.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): the token kinds, the delimiter and marker atoms, the
//! inline and block parsers with their mutually recursive `*Quot` functions, `document`, and the
//! `Coe` instances into `inline` and `block` (spec 002 FR16).
//!
//! Each parser is built from the combinators as Lean builds it (`onFirstUse fun _ => p` is
//! `{ fn := fun c s => p.fn c s }` with the default info, `p` built once here). A parser that
//! refers to a `*Quot` function holds its exported code, so the recursion goes back through the C
//! symbol, which dispatches here once the entry is on.

#![forbid(unsafe_code)]

use super::basic::{
    OrElseOnAntiquotBehavior, andthen, atomic, mk_antiquot, mk_parser, node, node_with_antiquot,
    not_followed_by, orelse, token_with_antiquot, with_antiquot, with_antiquot_fn,
};
use super::types::{
    has_error, input_at_end, input_get, input_next, input_of, mk_eoi_error, mk_error_at,
    mk_unexpected_error, set_pos, stack_back, state_pos,
};
use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;

fn s(x: &str) -> LString {
    LString::new(x)
}

/// A dotted name.
fn qn(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |p, c| Name::str(p, LString::new(c)))
}

/// `Lean.Doc.Parser.<x>`.
fn dn(x: &str) -> Name {
    qn(&format!("Lean.Doc.Parser.{x}"))
}

/// `p.fn c s`.
fn run(p: &Parser, c: &ParserContext, st: ParserState) -> ParserState {
    ParserState::from_obj(
        Closure::from_obj(p.r#fn().clone()).apply(vec![c.clone().into_obj(), st.into_obj()]),
    )
}

/// A `ParserFn` as a Lean closure over nothing.
fn parser_fn(
    f: impl Fn(&ParserContext, ParserState) -> ParserState + Send + Sync + 'static,
) -> Closure {
    Closure::from_fn_with(Vec::new(), 2, move |_, mut args| {
        let st = ParserState::from_obj(args.pop().expect("the parser state"));
        let c = ParserContext::from_obj(args.pop().expect("the parser context"));
        f(&c, st).into_obj()
    })
}

/// `{ fn := f }`: a parser with the default info.
fn quot_parser(f: Closure) -> Parser {
    mk_parser(super::doc_constants::default_info(), f)
}

/// `onFirstUse fun _ => p`: `p` built on first use, run by a closure with the default info.
fn on_first_use(p: &'static LeanLazy<Parser>) -> Parser {
    quot_parser(parser_fn(move |c, st| run(p.get(), c, st)))
}

/// `p₁ >> … >> pₙ` (right-associated, as `>>` is).
fn seq(ps: &[Parser]) -> Parser {
    let (last, init) = ps.split_last().expect("parsers");
    init.iter()
        .rev()
        .fold(last.clone(), |acc, p| andthen(p, &acc))
}

/// `p₁ <|> … <|> pₙ` (right-associated).
fn alts(ps: &[Parser]) -> Parser {
    let (last, init) = ps.split_last().expect("parsers");
    init.iter()
        .rev()
        .fold(last.clone(), |acc, p| orelse(p, &acc))
}

/// `many p`.
fn many(p: Parser) -> Parser {
    crate::grammar::extra::many(p)
}

/// `many1 p`.
fn many1(p: Parser) -> Parser {
    crate::grammar::extra::many1(p)
}

lean_obj::import! {
    /// `rawFn p trailingWs`.
    pap fn raw_fn_pap(p: Obj, trailing_ws: Obj) -> Closure = "l_Lean_Parser_rawFn___boxed" / 4;
    /// `inlineQuot`.
    pap fn inline_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_inlineQuot" / 2;
    /// `textQuot`.
    pap fn text_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_textQuot" / 2;
    /// `emphQuot`.
    pap fn emph_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_emphQuot" / 2;
    /// `boldQuot`.
    pap fn bold_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_boldQuot" / 2;
    /// `displayMathQuot`.
    pap fn display_math_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_displayMathQuot" / 2;
    /// `inlineMathQuot`.
    pap fn inline_math_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_inlineMathQuot" / 2;
    /// `mathQuot`.
    pap fn math_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_mathQuot" / 2;
    /// `linkQuot`.
    pap fn link_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_linkQuot" / 2;
    /// `imageQuot`.
    pap fn image_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_imageQuot" / 2;
    /// `footnoteQuot`.
    pap fn footnote_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_footnoteQuot" / 2;
    /// `linebreakQuot`.
    pap fn linebreak_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_linebreakQuot" / 2;
    /// `roleQuot`.
    pap fn role_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_roleQuot" / 2;
    /// `blockQuot`.
    pap fn block_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_blockQuot" / 2;
    /// `paraQuot`.
    pap fn para_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_paraQuot" / 2;
    /// `listItemQuot marker`.
    pap fn list_item_quot_pap(marker: Parser) -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_listItemQuot" / 3;
    /// `descItemQuot`.
    pap fn desc_item_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_descItemQuot" / 2;
    /// `ulQuot`.
    pap fn ul_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_ulQuot" / 2;
    /// `olQuot`.
    pap fn ol_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_olQuot" / 2;
    /// `dlQuot`.
    pap fn dl_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_dlQuot" / 2;
    /// `blockquoteQuot`.
    pap fn blockquote_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_blockquoteQuot" / 2;
    /// `codeblockQuot`.
    pap fn codeblock_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_codeblockQuot" / 2;
    /// `directiveQuot`.
    pap fn directive_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_directiveQuot" / 2;
    /// `headerQuot`.
    pap fn header_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_headerQuot" / 2;
    /// `linkRefQuot`.
    pap fn link_ref_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_linkRefQuot" / 2;
    /// `footnoteRefQuot`.
    pap fn footnote_ref_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_footnoteRefQuot" / 2;
    /// `metadataQuot`.
    pap fn metadata_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_metadataQuot" / 2;
    /// `commandQuot`.
    pap fn command_quot_pap() -> Closure = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_commandQuot" / 2;
    /// `TSyntax.getVersoBlocks`.
    pap fn get_verso_blocks_pap() -> Closure = "l_Lean_TSyntax_getVersoBlocks___boxed" / 1;
}

// ---------------------------------------------------------------------------------------------
// Token kinds

/// `versoTextKind`.
#[lean_obj::lean_export("Lean.Doc.versoTextKind", module = "Lean.DocString.Syntax")]
pub fn verso_text_kind() -> Name {
    dn("versoText")
}
/// `versoRefKind`.
#[lean_obj::lean_export("Lean.Doc.versoRefKind", module = "Lean.DocString.Syntax")]
pub fn verso_ref_kind() -> Name {
    dn("versoRef")
}
/// `versoLinkUrlKind`.
#[lean_obj::lean_export("Lean.Doc.versoLinkUrlKind", module = "Lean.DocString.Syntax")]
pub fn verso_link_url_kind() -> Name {
    dn("versoLinkUrl")
}
/// `versoLinkRefUrlKind`.
#[lean_obj::lean_export("Lean.Doc.versoLinkRefUrlKind", module = "Lean.DocString.Syntax")]
pub fn verso_link_ref_url_kind() -> Name {
    dn("versoLinkRefUrl")
}
/// `versoImageAltKind`.
#[lean_obj::lean_export("Lean.Doc.versoImageAltKind", module = "Lean.DocString.Syntax")]
pub fn verso_image_alt_kind() -> Name {
    dn("versoImageAlt")
}
/// `versoCodeKind`.
#[lean_obj::lean_export("Lean.Doc.versoCodeKind", module = "Lean.DocString.Syntax")]
pub fn verso_code_kind() -> Name {
    dn("versoCode")
}
/// `versoCodeLineKind`.
#[lean_obj::lean_export("Lean.Doc.versoCodeLineKind", module = "Lean.DocString.Syntax")]
pub fn verso_code_line_kind() -> Name {
    dn("versoCodeLine")
}
/// `versoCodeBlockKind`.
#[lean_obj::lean_export("Lean.Doc.versoCodeBlockKind", module = "Lean.DocString.Syntax")]
pub fn verso_code_block_kind() -> Name {
    dn("versoCodeBlock")
}
/// `parseFailureKind`.
#[lean_obj::lean_export("Lean.Doc.parseFailureKind", module = "Lean.DocString.Syntax")]
pub fn parse_failure_kind() -> Name {
    dn("parseFailure")
}

// ---------------------------------------------------------------------------------------------
// Atoms

/// `satisfyFn (· == ch) msg c s`.
fn satisfy_eq(ch: u32, msg: &str, c: &ParserContext, st: ParserState) -> ParserState {
    let x = input_of(c);
    let i = state_pos(&st);
    if input_at_end(x, i) {
        mk_eoi_error(st, List::nil())
    } else if input_get(x, i) == ch {
        set_pos(st, input_next(x, i))
    } else {
        mk_unexpected_error(st, s(msg), List::nil(), true)
    }
}

/// `takeWhile1Fn p msg c s`.
fn take_while1(
    p: impl Fn(u32) -> bool,
    msg: &str,
    c: &ParserContext,
    st: ParserState,
) -> ParserState {
    let x = input_of(c);
    let i = state_pos(&st);
    if input_at_end(x, i) {
        return mk_eoi_error(st, List::nil());
    }
    if !p(input_get(x, i)) {
        return mk_unexpected_error(st, s(msg), List::nil(), true);
    }
    // `takeWhileFn p`: `takeUntilFn (! p ·)`.
    let mut i = input_next(x, i);
    while !input_at_end(x, i) && p(input_get(x, i)) {
        i = input_next(x, i);
    }
    set_pos(st, i)
}

/// `atomOf s`'s scanner: the characters of `s` one at a time, a failure reported as the whole
/// atom expected where it would have begun.
fn atom_of_scan(lit: &LString, c: &ParserContext, st: ParserState) -> ParserState {
    let start = state_pos(&st);
    // `s.foldl (init := fun _ st => st) fun p ch => p >> satisfyFn (· == ch) ch.toString`.
    let mut st2 = st;
    for ch in lit.as_str().chars() {
        if has_error(&st2) {
            break;
        }
        st2 = satisfy_eq(ch as u32, &ch.to_string(), c, st2);
    }
    if has_error(&st2) {
        mk_error_at(st2, &format!("'{}'", lit.as_str()), start, None)
    } else {
        st2
    }
}

/// `atomOf s`: the literal characters of `s` as one atom that takes a position binder.
pub fn atom_of(lit: LString) -> Parser {
    let scan = Closure::from_fn_with(vec![lit.into_obj()], 2, |caps, mut args| {
        let st = ParserState::from_obj(args.pop().expect("the parser state"));
        let c = ParserContext::from_obj(args.pop().expect("the parser context"));
        atom_of_scan(&LString::from_obj(caps[0].clone()), &c, st).into_obj()
    });
    let raw = raw_fn_pap(scan.into_obj(), Obj::boxed(1));
    token_with_antiquot(quot_parser(raw))
}

/// `charRun ch`'s scanner.
fn char_run_scan(ch: u32, c: &ParserContext, st: ParserState) -> ParserState {
    let start = state_pos(&st);
    let ch_s = char::from_u32(ch).map(String::from).unwrap_or_default();
    let st2 = take_while1(|x| x == ch, &format!("'{ch_s}'"), c, st);
    if has_error(&st2) {
        mk_error_at(st2, &format!("one or more '{ch_s}'"), start, None)
    } else {
        st2
    }
}

/// `charRun ch`: a run of one or more `ch` as one atom.
pub fn char_run(ch: u32) -> Parser {
    let scan = Closure::from_fn_with(Vec::new(), 2, move |_, mut args| {
        let st = ParserState::from_obj(args.pop().expect("the parser state"));
        let c = ParserContext::from_obj(args.pop().expect("the parser context"));
        char_run_scan(ch, &c, st).into_obj()
    });
    let raw = raw_fn_pap(scan.into_obj(), Obj::boxed(1));
    token_with_antiquot(quot_parser(raw))
}

/// `bulletAtom`'s scanner: one of `*`, `-` and `+`, in a single scan.
fn bullet_scan(c: &ParserContext, st: ParserState) -> ParserState {
    let x = input_of(c);
    let i = state_pos(&st);
    if input_at_end(x, i) {
        return mk_eoi_error(st, List::nil());
    }
    let ch = input_get(x, i);
    if ch == '*' as u32 || ch == '-' as u32 || ch == '+' as u32 {
        set_pos(st, input_next(x, i))
    } else {
        mk_error_at(st, "'*', '-', or '+'", i, None)
    }
}

/// `numberAtom`'s scanner: digits, then `.` or `)`.
fn number_scan(c: &ParserContext, st: ParserState) -> ParserState {
    let start = state_pos(&st);
    let st2 = take_while1(|x| ('0' as u32..='9' as u32).contains(&x), "'0'-'9'", c, st);
    let st2 = if has_error(&st2) {
        st2
    } else {
        let x = input_of(c);
        let i = state_pos(&st2);
        if input_at_end(x, i) {
            mk_eoi_error(st2, List::nil())
        } else {
            let ch = input_get(x, i);
            if ch == '.' as u32 || ch == ')' as u32 {
                set_pos(st2, input_next(x, i))
            } else {
                mk_unexpected_error(st2, s("'.' or ')'"), List::nil(), true)
            }
        }
    };
    if has_error(&st2) {
        mk_error_at(st2, "a number followed by '.' or ')'", start, None)
    } else {
        st2
    }
}

/// `tokenWithAntiquot { fn := rawFn scan (trailingWs := true) }`.
fn raw_token(scan: fn(&ParserContext, ParserState) -> ParserState) -> Parser {
    let raw = raw_fn_pap(parser_fn(scan).into_obj(), Obj::boxed(1));
    token_with_antiquot(quot_parser(raw))
}

static BULLET_ATOM: LeanLazy<Parser> = LeanLazy::new(|| raw_token(bullet_scan));
/// `bulletAtom`: an unordered list item's marker as one atom.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.bulletAtom",
    module = "Lean.DocString.Syntax"
)]
pub fn bullet_atom() -> Parser {
    on_first_use(&BULLET_ATOM)
}

static NUMBER_ATOM: LeanLazy<Parser> = LeanLazy::new(|| raw_token(number_scan));
/// `numberAtom`: an ordered list item's marker as one atom.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.numberAtom",
    module = "Lean.DocString.Syntax"
)]
pub fn number_atom() -> Parser {
    on_first_use(&NUMBER_ATOM)
}

static METADATA_CONTENTS: LeanLazy<Parser> = LeanLazy::new(|| {
    with_antiquot(
        &mk_antiquot(
            &s("metadataContents"),
            &qn("Lean.Parser.Term.structInstFields"),
            true,
            false,
        ),
        &crate::grammar::term_basic::term_struct_inst_fields(crate::grammar::extra::sep_by_indent(
            crate::lean_globals::lean::parser::term::basic::STRUCT_INST_FIELD
                .get()
                .clone(),
            s(", "),
            super::basic::symbol(&s(", ")),
            true,
        )),
    )
});

/// `metadataContentsLit`: the fields of a structure instance, with `%%%` a token while they are
/// read.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.metadataContentsLit",
    module = "Lean.DocString.Syntax"
)]
pub fn metadata_contents_lit() -> Parser {
    let add_token = Closure::from_fn_with(Vec::new(), 1, |_, mut args| {
        let core = ParserContextCore::from_obj(args.pop().expect("the parser context"));
        let tokens = lean_obj::retype(crate::data::data::trie::insert(
            lean_obj::retype(core.tokens().clone()),
            &s("%%%"),
            lean_obj::Value::into_obj(s("%%%")),
        ));
        core.with_tokens(tokens).into_obj()
    });
    let add_token = add_token.into_obj();
    quot_parser(Closure::from_fn_with(
        vec![add_token],
        2,
        |caps, mut args| {
            let st = ParserState::from_obj(args.pop().expect("the parser state"));
            let c = ParserContext::from_obj(args.pop().expect("the parser context"));
            crate::parser::safe::entries::adapt_uncacheable_context_fn(
                caps[0].clone(),
                METADATA_CONTENTS.get().r#fn().clone(),
                c,
                st,
            )
            .into_obj()
        },
    ))
}

// ---------------------------------------------------------------------------------------------
// Markers and delimiters

static HEADER_MARKER: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("headerMarker"),
        &dn("headerMarker"),
        &char_run('#' as u32),
        false,
    )
});
/// `headerMarker`.
#[lean_obj::lean_export("Lean.Doc.Parser.headerMarker", module = "Lean.DocString.Syntax")]
pub fn header_marker() -> Parser {
    on_first_use(&HEADER_MARKER)
}

static LIST_MARKER: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("listMarker"),
        &dn("listMarker"),
        &orelse(
            &atomic(
                crate::lean_globals::lean::doc_string::syntax::BULLET_ATOM
                    .get()
                    .clone(),
            ),
            crate::lean_globals::lean::doc_string::syntax::NUMBER_ATOM.get(),
        ),
        false,
    )
});
/// `listMarker`.
#[lean_obj::lean_export("Lean.Doc.Parser.listMarker", module = "Lean.DocString.Syntax")]
pub fn list_marker() -> Parser {
    on_first_use(&LIST_MARKER)
}

static UNORDERED_LIST_MARKER: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("listMarker"),
        &dn("listMarker"),
        crate::lean_globals::lean::doc_string::syntax::BULLET_ATOM.get(),
        false,
    )
});
/// `unorderedListMarker`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.unorderedListMarker",
    module = "Lean.DocString.Syntax"
)]
pub fn unordered_list_marker() -> Parser {
    on_first_use(&UNORDERED_LIST_MARKER)
}

static ORDERED_LIST_MARKER: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("listMarker"),
        &dn("listMarker"),
        crate::lean_globals::lean::doc_string::syntax::NUMBER_ATOM.get(),
        false,
    )
});
/// `orderedListMarker`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.orderedListMarker",
    module = "Lean.DocString.Syntax"
)]
pub fn ordered_list_marker() -> Parser {
    on_first_use(&ORDERED_LIST_MARKER)
}

static DESC_ITEM_MARKER: LeanLazy<Parser> = LeanLazy::new(|| {
    let colon = quot_parser(parser_fn(|c, st| satisfy_eq(':' as u32, "':'", c, st)));
    atomic(andthen(
        &atom_of(s(":")),
        &not_followed_by(&colon, s("':'")),
    ))
});
/// `descItemMarker`: the `:` that introduces a description list item.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.descItemMarker",
    module = "Lean.DocString.Syntax"
)]
pub fn desc_item_marker() -> Parser {
    on_first_use(&DESC_ITEM_MARKER)
}

/// `nodeWithAntiquot name decl_name% (charRun ch)`.
fn run_node(name: &str, ch: char) -> Parser {
    node_with_antiquot(&s(name), &dn(name), &char_run(ch as u32), false)
}

static EMPH_DELIMITER: LeanLazy<Parser> = LeanLazy::new(|| run_node("emphDelimiter", '_'));
/// `emphDelimiter`.
#[lean_obj::lean_export("Lean.Doc.Parser.emphDelimiter", module = "Lean.DocString.Syntax")]
pub fn emph_delimiter() -> Parser {
    on_first_use(&EMPH_DELIMITER)
}

static BOLD_DELIMITER: LeanLazy<Parser> = LeanLazy::new(|| run_node("boldDelimiter", '*'));
/// `boldDelimiter`.
#[lean_obj::lean_export("Lean.Doc.Parser.boldDelimiter", module = "Lean.DocString.Syntax")]
pub fn bold_delimiter() -> Parser {
    on_first_use(&BOLD_DELIMITER)
}

static CODE_DELIMITER: LeanLazy<Parser> = LeanLazy::new(|| run_node("codeDelimiter", '`'));
/// `codeDelimiter`.
#[lean_obj::lean_export("Lean.Doc.Parser.codeDelimiter", module = "Lean.DocString.Syntax")]
pub fn code_delimiter() -> Parser {
    on_first_use(&CODE_DELIMITER)
}

static CODE_BLOCK_FENCE: LeanLazy<Parser> = LeanLazy::new(|| run_node("codeBlockFence", '`'));
/// `codeBlockFence`.
#[lean_obj::lean_export("Lean.Doc.Parser.codeBlockFence", module = "Lean.DocString.Syntax")]
pub fn code_block_fence() -> Parser {
    on_first_use(&CODE_BLOCK_FENCE)
}

static INLINE_MATH_MARKER: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("inlineMathMarker"),
        &dn("inlineMathMarker"),
        &atom_of(s("$")),
        false,
    )
});
/// `inlineMathMarker`.
#[lean_obj::lean_export("Lean.Doc.Parser.inlineMathMarker", module = "Lean.DocString.Syntax")]
pub fn inline_math_marker() -> Parser {
    on_first_use(&INLINE_MATH_MARKER)
}

static DISPLAY_MATH_MARKER: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("displayMathMarker"),
        &dn("displayMathMarker"),
        &atom_of(s("$$")),
        false,
    )
});
/// `displayMathMarker`.
#[lean_obj::lean_export("Lean.Doc.Parser.displayMathMarker", module = "Lean.DocString.Syntax")]
pub fn display_math_marker() -> Parser {
    on_first_use(&DISPLAY_MATH_MARKER)
}

static DIRECTIVE_DELIMITER: LeanLazy<Parser> =
    LeanLazy::new(|| run_node("directiveDelimiter", ':'));
/// `directiveDelimiter`.
#[lean_obj::lean_export("Lean.Doc.Parser.directiveDelimiter", module = "Lean.DocString.Syntax")]
pub fn directive_delimiter() -> Parser {
    on_first_use(&DIRECTIVE_DELIMITER)
}

/// `runLength stx`: the length of a delimiter node's one atom.
pub fn run_length(stx: &Syntax) -> Option<Nat> {
    let SyntaxView::Node { args, .. } = stx.view() else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    match args.get(0).expect("one argument").view() {
        SyntaxView::Atom { val, .. } => Some(Nat::from_u64(val.as_str().chars().count() as u64)),
        _ => None,
    }
}

/// `matchingDelimiterLengths delim ch contents`: `contents` between two delimiters of `ch`, the
/// closing one as long as the opening one.
pub fn matching_delimiter_lengths(
    delim: &Parser,
    ch: u32,
    contents: &Parser,
    c: &ParserContext,
    st: ParserState,
) -> ParserState {
    let st = run(delim, c, st);
    if has_error(&st) {
        return st;
    }
    let opener = stack_back(st.stx_stack());
    let st = run(contents, c, st);
    if has_error(&st) {
        return st;
    }
    let closer_pos = state_pos(&st);
    let st = run(delim, c, st);
    if has_error(&st) {
        return st;
    }
    let closer = stack_back(st.stx_stack());
    match (run_length(&opener), run_length(&closer)) {
        (Some(o), Some(cl)) if o != cl => {
            let ch_s = char::from_u32(ch).map(String::from).unwrap_or_default();
            let run: String = ch_s.repeat(o.to_u64().unwrap_or(0) as usize);
            mk_error_at(
                st,
                &format!("'{run}' to close what '{run}' opened"),
                closer_pos,
                None,
            )
        }
        _ => st,
    }
}

/// `{ fn := matchingDelimiterLengths delim ch contents }`.
fn matching(delim: Parser, ch: char, contents: Parser) -> Parser {
    let caps = vec![delim.into_obj(), contents.into_obj()];
    quot_parser(Closure::from_fn_with(caps, 2, move |caps, mut args| {
        let st = ParserState::from_obj(args.pop().expect("the parser state"));
        let c = ParserContext::from_obj(args.pop().expect("the parser context"));
        matching_delimiter_lengths(
            &Parser::from_obj(caps[0].clone()),
            ch as u32,
            &Parser::from_obj(caps[1].clone()),
            &c,
            st,
        )
        .into_obj()
    }))
}

static INLINE_CODE: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("code"),
        &qn("Lean.Doc.Parser.Inline.code"),
        &matching(
            crate::lean_globals::lean::doc_string::syntax::CODE_DELIMITER
                .get()
                .clone(),
            '`',
            crate::lean_globals::lean::doc_string::syntax::VERSO_CODE
                .get()
                .clone(),
        ),
        false,
    )
});
/// `inlineCode`: inline code, alone and as the content of mathematical notation.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.inlineCode",
    module = "Lean.DocString.Syntax"
)]
pub fn inline_code() -> Parser {
    on_first_use(&INLINE_CODE)
}

// ---------------------------------------------------------------------------------------------
// Inline elements

/// `{ fn := inlineQuot }`, under `atomic`.
fn atomic_inline() -> Parser {
    atomic(quot_parser(inline_quot_pap()))
}

/// `{ fn := blockQuot }`, under `atomic`.
fn atomic_block() -> Parser {
    atomic(quot_parser(block_quot_pap()))
}

/// `(nodeWithAntiquot name kind p).fn c s`.
fn node_run(cell: &'static LeanLazy<Parser>, c: &ParserContext, st: ParserState) -> ParserState {
    run(cell.get(), c, st)
}

static INLINE_ALTS: LeanLazy<Parser> = LeanLazy::new(|| {
    alts(&[
        quot_parser(text_quot_pap()),
        quot_parser(emph_quot_pap()),
        quot_parser(bold_quot_pap()),
        crate::lean_globals::lean::doc_string::syntax::INLINE_CODE
            .get()
            .clone(),
        quot_parser(math_quot_pap()),
        quot_parser(footnote_quot_pap()),
        quot_parser(link_quot_pap()),
        quot_parser(image_quot_pap()),
        quot_parser(linebreak_quot_pap()),
        quot_parser(role_quot_pap()),
    ])
});
static INLINE_ANTIQUOT: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("inline"), &dn("inline"), true, true));

/// `inlineQuot`: any inline element, an antiquotation accepted without backtracking into the
/// alternatives.
pub fn inline_quot(c: &ParserContext, st: ParserState) -> ParserState {
    with_antiquot_fn(
        Closure::from_obj(INLINE_ANTIQUOT.get().r#fn().clone()),
        Closure::from_obj(INLINE_ALTS.get().r#fn().clone()),
        OrElseOnAntiquotBehavior::AcceptLhs,
        c.clone(),
        st,
    )
}

static TEXT_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("text"),
        &dn("Inline.text"),
        crate::lean_globals::lean::doc_string::syntax::VERSO_TEXT.get(),
        false,
    )
});
/// `textQuot`.
pub fn text_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&TEXT_QUOT, c, st)
}

static EMPH_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("emph"),
        &dn("Inline.emph"),
        &matching(
            crate::lean_globals::lean::doc_string::syntax::EMPH_DELIMITER
                .get()
                .clone(),
            '_',
            many(atomic_inline()),
        ),
        false,
    )
});
/// `emphQuot`.
pub fn emph_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&EMPH_QUOT, c, st)
}

static BOLD_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("bold"),
        &dn("Inline.bold"),
        &matching(
            crate::lean_globals::lean::doc_string::syntax::BOLD_DELIMITER
                .get()
                .clone(),
            '*',
            many(atomic_inline()),
        ),
        false,
    )
});
/// `boldQuot`.
pub fn bold_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&BOLD_QUOT, c, st)
}

static DISPLAY_MATH_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("display_math"),
        &dn("Inline.display_math"),
        &seq(&[
            crate::lean_globals::lean::doc_string::syntax::DISPLAY_MATH_MARKER
                .get()
                .clone(),
            crate::lean_globals::lean::doc_string::syntax::INLINE_CODE
                .get()
                .clone(),
        ]),
        false,
    )
});
/// `displayMathQuot`.
pub fn display_math_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&DISPLAY_MATH_QUOT, c, st)
}

static INLINE_MATH_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("inline_math"),
        &dn("Inline.inline_math"),
        &seq(&[
            crate::lean_globals::lean::doc_string::syntax::INLINE_MATH_MARKER
                .get()
                .clone(),
            crate::lean_globals::lean::doc_string::syntax::INLINE_CODE
                .get()
                .clone(),
        ]),
        false,
    )
});
/// `inlineMathQuot`.
pub fn inline_math_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&INLINE_MATH_QUOT, c, st)
}

static MATH_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    orelse(
        &atomic(quot_parser(display_math_quot_pap())),
        &quot_parser(inline_math_quot_pap()),
    )
});
/// `mathQuot`.
pub fn math_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&MATH_QUOT, c, st)
}

static LINK_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("link"),
        &dn("Inline.link"),
        &seq(&[
            atom_of(s("[")),
            many(atomic_inline()),
            atom_of(s("]")),
            crate::lean_globals::lean::doc_string::syntax::LINK_TARGET
                .get()
                .clone(),
        ]),
        false,
    )
});
/// `linkQuot`.
pub fn link_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&LINK_QUOT, c, st)
}

static IMAGE_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("image"),
        &dn("Inline.image"),
        &seq(&[
            atom_of(s("![")),
            crate::lean_globals::lean::doc_string::syntax::VERSO_IMAGE_ALT
                .get()
                .clone(),
            atom_of(s("]")),
            crate::lean_globals::lean::doc_string::syntax::LINK_TARGET
                .get()
                .clone(),
        ]),
        false,
    )
});
/// `imageQuot`.
pub fn image_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&IMAGE_QUOT, c, st)
}

static FOOTNOTE_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("footnote"),
        &dn("Inline.footnote"),
        &seq(&[
            atom_of(s("[^")),
            crate::lean_globals::lean::doc_string::syntax::VERSO_REF
                .get()
                .clone(),
            atom_of(s("]")),
        ]),
        false,
    )
});
/// `footnoteQuot`.
pub fn footnote_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&FOOTNOTE_QUOT, c, st)
}

static LINEBREAK_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("linebreak"),
        &dn("Inline.linebreak"),
        &char_run('\n' as u32),
        false,
    )
});
/// `linebreakQuot`.
pub fn linebreak_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&LINEBREAK_QUOT, c, st)
}

static ROLE_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    let null = super::basic::null_kind();
    let bracketed = seq(&[
        node(&null, &atom_of(s("["))),
        many(atomic_inline()),
        node(&null, &atom_of(s("]"))),
    ]);
    let bare = seq(&[
        node(&null, crate::lean_globals::lean::parser::basic::SKIP.get()),
        many1(atomic_inline()),
        node(&null, crate::lean_globals::lean::parser::basic::SKIP.get()),
    ]);
    node_with_antiquot(
        &s("role"),
        &dn("Inline.role"),
        &seq(&[
            atom_of(s("{")),
            crate::lean_globals::lean::parser::extra::IDENT
                .get()
                .clone(),
            many(
                crate::lean_globals::lean::doc_string::syntax::ARG
                    .get()
                    .clone(),
            ),
            atom_of(s("}")),
            orelse(&bracketed, &bare),
        ]),
        false,
    )
});
/// `roleQuot`.
pub fn role_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&ROLE_QUOT, c, st)
}

// ---------------------------------------------------------------------------------------------
// Block elements

static BLOCK_ALTS: LeanLazy<Parser> = LeanLazy::new(|| {
    alts(&[
        quot_parser(ul_quot_pap()),
        quot_parser(ol_quot_pap()),
        quot_parser(dl_quot_pap()),
        quot_parser(blockquote_quot_pap()),
        quot_parser(codeblock_quot_pap()),
        quot_parser(directive_quot_pap()),
        quot_parser(header_quot_pap()),
        quot_parser(footnote_ref_quot_pap()),
        quot_parser(link_ref_quot_pap()),
        quot_parser(metadata_quot_pap()),
        quot_parser(command_quot_pap()),
        quot_parser(para_quot_pap()),
    ])
});
static BLOCK_ANTIQUOT: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("block"), &dn("block"), true, true));

/// `blockQuot`: any block element, an antiquotation accepted without backtracking into the
/// alternatives.
pub fn block_quot(c: &ParserContext, st: ParserState) -> ParserState {
    with_antiquot_fn(
        Closure::from_obj(BLOCK_ANTIQUOT.get().r#fn().clone()),
        Closure::from_obj(BLOCK_ALTS.get().r#fn().clone()),
        OrElseOnAntiquotBehavior::AcceptLhs,
        c.clone(),
        st,
    )
}

static PARA_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("para"),
        &dn("Block.para"),
        &many1(atomic_inline()),
        false,
    )
});
/// `paraQuot`.
pub fn para_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&PARA_QUOT, c, st)
}

/// `listItemQuot marker`.
pub fn list_item_quot(marker: &Parser, c: &ParserContext, st: ParserState) -> ParserState {
    let p = node_with_antiquot(
        &s("ListItem.item"),
        &dn("ListItem.item"),
        &andthen(marker, &many(atomic_block())),
        false,
    );
    run(&p, c, st)
}

static DESC_ITEM_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("DescItem.item"),
        &dn("DescItem.item"),
        &seq(&[
            crate::lean_globals::lean::doc_string::syntax::DESC_ITEM_MARKER
                .get()
                .clone(),
            many(atomic_inline()),
            many(atomic_block()),
        ]),
        false,
    )
});
/// `descItemQuot`.
pub fn desc_item_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&DESC_ITEM_QUOT, c, st)
}

static UL_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    let item = atomic(quot_parser(list_item_quot_pap(
        crate::lean_globals::lean::doc_string::syntax::UNORDERED_LIST_MARKER
            .get()
            .clone(),
    )));
    node_with_antiquot(&s("ul"), &dn("Block.ul"), &many1(item), false)
});
/// `ulQuot`.
pub fn ul_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&UL_QUOT, c, st)
}

static OL_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    let item = atomic(quot_parser(list_item_quot_pap(
        crate::lean_globals::lean::doc_string::syntax::ORDERED_LIST_MARKER
            .get()
            .clone(),
    )));
    node_with_antiquot(&s("ol"), &dn("Block.ol"), &many1(item), false)
});
/// `olQuot`.
pub fn ol_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&OL_QUOT, c, st)
}

static DL_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("dl"),
        &dn("Block.dl"),
        &many1(atomic(quot_parser(desc_item_quot_pap()))),
        false,
    )
});
/// `dlQuot`.
pub fn dl_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&DL_QUOT, c, st)
}

static BLOCKQUOTE_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("blockquote"),
        &dn("Block.blockquote"),
        &andthen(&atom_of(s(">")), &many(atomic_block())),
        false,
    )
});
/// `blockquoteQuot`.
pub fn blockquote_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&BLOCKQUOTE_QUOT, c, st)
}

static CODEBLOCK_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("codeblock"),
        &dn("Block.codeblock"),
        &seq(&[
            crate::lean_globals::lean::doc_string::syntax::CODE_BLOCK_FENCE
                .get()
                .clone(),
            crate::grammar::extra::optional(andthen(
                crate::lean_globals::lean::parser::extra::IDENT.get(),
                &many(
                    crate::lean_globals::lean::doc_string::syntax::ARG
                        .get()
                        .clone(),
                ),
            )),
            crate::lean_globals::lean::doc_string::syntax::VERSO_CODE_BLOCK
                .get()
                .clone(),
            crate::lean_globals::lean::doc_string::syntax::CODE_BLOCK_FENCE
                .get()
                .clone(),
        ]),
        false,
    )
});
/// `codeblockQuot`.
pub fn codeblock_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&CODEBLOCK_QUOT, c, st)
}

static DIRECTIVE_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("directive"),
        &dn("Block.directive"),
        &seq(&[
            crate::lean_globals::lean::doc_string::syntax::DIRECTIVE_DELIMITER
                .get()
                .clone(),
            crate::lean_globals::lean::parser::extra::IDENT
                .get()
                .clone(),
            many(
                crate::lean_globals::lean::doc_string::syntax::ARG
                    .get()
                    .clone(),
            ),
            many(atomic_block()),
            crate::lean_globals::lean::doc_string::syntax::DIRECTIVE_DELIMITER
                .get()
                .clone(),
        ]),
        false,
    )
});
/// `directiveQuot`.
pub fn directive_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&DIRECTIVE_QUOT, c, st)
}

static HEADER_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("header"),
        &dn("Block.header"),
        &andthen(
            crate::lean_globals::lean::doc_string::syntax::HEADER_MARKER.get(),
            &many1(atomic_inline()),
        ),
        false,
    )
});
/// `headerQuot`.
pub fn header_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&HEADER_QUOT, c, st)
}

static LINK_REF_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("link_ref"),
        &dn("Block.link_ref"),
        &seq(&[
            atom_of(s("[")),
            crate::lean_globals::lean::doc_string::syntax::VERSO_REF
                .get()
                .clone(),
            atom_of(s("]:")),
            crate::lean_globals::lean::doc_string::syntax::VERSO_LINK_REF_URL
                .get()
                .clone(),
        ]),
        false,
    )
});
/// `linkRefQuot`.
pub fn link_ref_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&LINK_REF_QUOT, c, st)
}

static FOOTNOTE_REF_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("footnote_ref"),
        &dn("Block.footnote_ref"),
        &seq(&[
            atom_of(s("[^")),
            crate::lean_globals::lean::doc_string::syntax::VERSO_REF
                .get()
                .clone(),
            atom_of(s("]:")),
            many(atomic_inline()),
        ]),
        false,
    )
});
/// `footnoteRefQuot`.
pub fn footnote_ref_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&FOOTNOTE_REF_QUOT, c, st)
}

static METADATA_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("metadata_block"),
        &dn("Block.metadata_block"),
        &seq(&[
            atom_of(s("%%%")),
            crate::lean_globals::lean::doc_string::syntax::METADATA_CONTENTS_LIT
                .get()
                .clone(),
            atom_of(s("%%%")),
        ]),
        false,
    )
});
/// `metadataQuot`.
pub fn metadata_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&METADATA_QUOT, c, st)
}

static COMMAND_QUOT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("command"),
        &dn("Block.command"),
        &seq(&[
            atom_of(s("{")),
            crate::lean_globals::lean::parser::extra::IDENT
                .get()
                .clone(),
            many(
                crate::lean_globals::lean::doc_string::syntax::ARG
                    .get()
                    .clone(),
            ),
            atom_of(s("}")),
        ]),
        false,
    )
});
/// `commandQuot`.
pub fn command_quot(c: &ParserContext, st: ParserState) -> ParserState {
    node_run(&COMMAND_QUOT, c, st)
}

// ---------------------------------------------------------------------------------------------
// The parsers

/// `Inline.text`.
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.text", module = "Lean.DocString.Syntax")]
pub fn inline_text() -> Parser {
    quot_parser(text_quot_pap())
}
/// Emphasis, often rendered as italics.
///
/// Emphasis may be nested by using longer sequences of `_` for the outer delimiters.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.emph",
    lean_src = "Lean/DocString/Syntax.lean:704",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.emph", module = "Lean.DocString.Syntax")]
pub fn inline_emph() -> Parser {
    quot_parser(emph_quot_pap())
}
/// Bold emphasis.
///
/// A single `*` suffices to make text bold. Use `_` for emphasis.
///
/// Bold text may be nested by using longer sequences of `*` for the outer delimiters.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.bold",
    lean_src = "Lean/DocString/Syntax.lean:555",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.bold", module = "Lean.DocString.Syntax")]
pub fn inline_bold() -> Parser {
    quot_parser(bold_quot_pap())
}
/// Literal code.
///
/// Code may begin with any non-zero number of backticks. It must be terminated with the same number,
/// and it may not contain a sequence of backticks that is at least as long as its starting or ending
/// delimiters.
///
/// If the first and last characters are space, and it contains at least one non-space character, then
/// the resulting string has a single space stripped from each end. Thus, ``` `` `x `` ``` represents
/// ``"`x"``, not ``" `x "``.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.code",
    lean_src = "Lean/DocString/Syntax.lean:28",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.code", module = "Lean.DocString.Syntax")]
pub fn inline_code_parser() -> Parser {
    crate::lean_globals::lean::doc_string::syntax::INLINE_CODE
        .get()
        .clone()
}
/// Inline mathematical notation (equivalent to LaTeX's `$` notation)
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.inline_math",
    lean_src = "Lean/DocString/Syntax.lean:729",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.inline_math", module = "Lean.DocString.Syntax")]
pub fn inline_inline_math() -> Parser {
    quot_parser(inline_math_quot_pap())
}
/// Display-mode mathematical notation
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.display_math",
    lean_src = "Lean/DocString/Syntax.lean:732",
    doc
)]
#[lean_obj::lean_export(
    "Lean.Doc.Parser.Inline.display_math",
    module = "Lean.DocString.Syntax"
)]
pub fn inline_display_math() -> Parser {
    quot_parser(display_math_quot_pap())
}
/// A link. The link's target may either be a concrete URL (written in parentheses) or a named URL
/// (written in square brackets).
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.link",
    lean_src = "Lean/DocString/Syntax.lean:69",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.link", module = "Lean.DocString.Syntax")]
pub fn inline_link() -> Parser {
    quot_parser(link_quot_pap())
}
/// An image, with alternate text and a URL.
///
/// The alternate text is a plain string, rather than Verso markup.
///
/// The image URL may either be a concrete URL (written in parentheses) or a named URL (written in
/// square brackets).
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.image",
    lean_src = "Lean/DocString/Syntax.lean:151",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.image", module = "Lean.DocString.Syntax")]
pub fn inline_image() -> Parser {
    quot_parser(image_quot_pap())
}
/// A footnote use site.
///
/// Footnotes must be defined elsewhere using the `[^NAME]: TEXT` syntax.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.footnote",
    lean_src = "Lean/DocString/Syntax.lean:69",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.footnote", module = "Lean.DocString.Syntax")]
pub fn inline_footnote() -> Parser {
    quot_parser(footnote_quot_pap())
}
/// `Inline.linebreak`.
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.linebreak", module = "Lean.DocString.Syntax")]
pub fn inline_linebreak() -> Parser {
    quot_parser(linebreak_quot_pap())
}
/// A _role_ is an extension to the Verso document language in an inline position.
///
/// Text is given a role using the following syntax: `{NAME ARGS*}[CONTENT]`. The `NAME` is an
/// identifier that determines which role is being used, akin to a function name. Each of the `ARGS` may
/// have the following forms:
/// * A value, which is a string literal, natural number, or identifier
/// * A named argument, of the form `(NAME := VALUE)`
/// * A flag, of the form `+NAME` or `-NAME`
///
/// The `CONTENT` is a sequence of inline content. If there is only one piece of content and it has
/// beginning and ending delimiters (e.g. code literals, links, or images, but not ordinary text), then
/// the `[` and `]` may be omitted. In particular, `` {NAME ARGS*}`x` `` is equivalent to
/// ``{NAME ARGS*}[`x`]``.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Inline.role",
    lean_src = "Lean/DocString/Syntax.lean:760",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Inline.role", module = "Lean.DocString.Syntax")]
pub fn inline_role() -> Parser {
    quot_parser(role_quot_pap())
}
/// `inline`.
#[lean_obj::lean_export("Lean.Doc.Parser.inline", module = "Lean.DocString.Syntax")]
pub fn inline() -> Parser {
    quot_parser(inline_quot_pap())
}
/// A list item
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.ListItem.item",
    lean_src = "Lean/DocString/Syntax.lean:533",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.ListItem.item", module = "Lean.DocString.Syntax")]
pub fn list_item_item() -> Parser {
    quot_parser(list_item_quot_pap(
        crate::lean_globals::lean::doc_string::syntax::LIST_MARKER
            .get()
            .clone(),
    ))
}
/// A description of an item
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.DescItem.item",
    lean_src = "Lean/DocString/Syntax.lean:533",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.DescItem.item", module = "Lean.DocString.Syntax")]
pub fn desc_item_item() -> Parser {
    quot_parser(desc_item_quot_pap())
}
/// Paragraph
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.para",
    lean_src = "Lean/DocString/Syntax.lean:872",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.para", module = "Lean.DocString.Syntax")]
pub fn block_para() -> Parser {
    quot_parser(para_quot_pap())
}
/// Unordered List
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.ul",
    lean_src = "Lean/DocString/Syntax.lean:875",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.ul", module = "Lean.DocString.Syntax")]
pub fn block_ul() -> Parser {
    quot_parser(ul_quot_pap())
}
/// Ordered list
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.ol",
    lean_src = "Lean/DocString/Syntax.lean:878",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.ol", module = "Lean.DocString.Syntax")]
pub fn block_ol() -> Parser {
    quot_parser(ol_quot_pap())
}
/// Description list
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.dl",
    lean_src = "Lean/DocString/Syntax.lean:881",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.dl", module = "Lean.DocString.Syntax")]
pub fn block_dl() -> Parser {
    quot_parser(dl_quot_pap())
}
/// A quotation, which contains a sequence of blocks that are at least as indented as the `>`.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.blockquote",
    lean_src = "Lean/DocString/Syntax.lean:886",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.blockquote", module = "Lean.DocString.Syntax")]
pub fn block_blockquote() -> Parser {
    quot_parser(blockquote_quot_pap())
}
/// A code block that contains literal code. The contents of a code block are not written in Verso
/// syntax.
///
/// Code blocks have the following syntax:
/// ````
/// ```(NAME ARGS*)?
/// CONTENT
/// ```
/// ````
///
/// `CONTENT` is a literal string. If the `CONTENT` contains a sequence of three or more backticks, then
/// the opening and closing ` ``` ` (called _fences_) must have more backticks than the longest
/// sequence in `CONTENT`. Additionally, the opening and closing fences must have the same number of
/// backticks.
///
/// If `NAME` and `ARGS` are not provided, then the code block represents literal text. If provided, the
/// `NAME` is an identifier that selects an interpretation of the block. Unlike Markdown, this name is
/// not necessarily the language in which the code is written, though many custom code blocks are, in
/// practice, named after the language that they contain. `NAME` is more akin to a function name that
/// determines the interpretation of the code block's contents. Each of the `ARGS` may have the
/// following forms:
/// * A value, which is a string literal, natural number, or identifier
/// * A named argument, of the form `(NAME := VALUE)`
/// * A flag, of the form `+NAME` or `-NAME`
///
/// The `CONTENT` is interpreted according to the indentation of the fences. If the fences are indented
/// `n` spaces, then `n` spaces are removed from the start of each line of `CONTENT`.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.codeblock",
    lean_src = "Lean/DocString/Syntax.lean:917",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.codeblock", module = "Lean.DocString.Syntax")]
pub fn block_codeblock() -> Parser {
    quot_parser(codeblock_quot_pap())
}
/// A _directive_, which is an extension to the Verso language in block position. The contents of a
/// directive are written in Verso syntax.
///
/// Directives have the following syntax:
/// ```
/// :::NAME ARGS*
/// CONTENT*
/// :::
/// ```
///
/// The `NAME` is an identifier that determines which directive is being used, akin to a function name.
/// Each of the `ARGS` may have the following forms:
/// * A value, which is a string literal, natural number, or identifier
/// * A named argument, of the form `(NAME := VALUE)`
/// * A flag, of the form `+NAME` or `-NAME`
///
/// The `CONTENT` is a sequence of block content. Directives may be nested by using more colons in
/// the outer directive. For example:
/// ```
/// ::::outer +flag (arg := 5)
/// A paragraph.
/// :::inner "label"
/// * 1
/// * 2
/// :::
/// ::::
/// ```
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.directive",
    lean_src = "Lean/DocString/Syntax.lean:921",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.directive", module = "Lean.DocString.Syntax")]
pub fn block_directive() -> Parser {
    quot_parser(directive_quot_pap())
}
/// A header
///
/// Headers must be correctly nested to form a tree structure. The first header in a document must
/// start with `#`, and subsequent headers must have at most one more `#` than the preceding header.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.header",
    lean_src = "Lean/DocString/Syntax.lean:952",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.header", module = "Lean.DocString.Syntax")]
pub fn block_header() -> Parser {
    quot_parser(header_quot_pap())
}
/// A named URL that can be used in links and images.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.link_ref",
    lean_src = "Lean/DocString/Syntax.lean:963",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.link_ref", module = "Lean.DocString.Syntax")]
pub fn block_link_ref() -> Parser {
    quot_parser(link_ref_quot_pap())
}
/// A footnote definition.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.footnote_ref",
    lean_src = "Lean/DocString/Syntax.lean:968",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.footnote_ref", module = "Lean.DocString.Syntax")]
pub fn block_footnote_ref() -> Parser {
    quot_parser(footnote_ref_quot_pap())
}
/// Metadata for the preceding header.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.metadata_block",
    lean_src = "Lean/DocString/Syntax.lean:973",
    doc
)]
#[lean_obj::lean_export(
    "Lean.Doc.Parser.Block.metadata_block",
    module = "Lean.DocString.Syntax"
)]
pub fn block_metadata_block() -> Parser {
    quot_parser(metadata_quot_pap())
}
/// A block-level command, which invokes an extension during documentation processing.
///
/// The `NAME` is an identifier that determines which command is being used, akin to a function name.
/// Each of the `ARGS` may have the following forms:
/// * A value, which is a string literal, natural number, or identifier
/// * A named argument, of the form `(NAME := VALUE)`
/// * A flag, of the form `+NAME` or `-NAME`
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Block.command",
    lean_src = "Lean/DocString/Syntax.lean:977",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Block.command", module = "Lean.DocString.Syntax")]
pub fn block_command() -> Parser {
    quot_parser(command_quot_pap())
}
/// `block`.
#[lean_obj::lean_export("Lean.Doc.Parser.block", module = "Lean.DocString.Syntax")]
pub fn block() -> Parser {
    quot_parser(block_quot_pap())
}

static DOCUMENT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("document"),
        &dn("document"),
        &many(atomic(
            crate::lean_globals::lean::doc_string::syntax::BLOCK
                .get()
                .clone(),
        )),
        false,
    )
});
/// `document`: a Verso document, a sequence of blocks.
#[lean_obj::lean_export("Lean.Doc.Parser.document", module = "Lean.DocString.Syntax")]
pub fn document() -> Parser {
    on_first_use(&DOCUMENT)
}

// ---------------------------------------------------------------------------------------------
// The `Coe` instances

/// `fun s => ⟨s⟩`, the coercion of every inline or block element into `inline` or `block`: one
/// closure, which every instance shares.
static COE_ID: LeanLazy<Obj> = LeanLazy::new(|| {
    Closure::from_fn_with(Vec::new(), 1, |_, mut args| args.pop().expect("the syntax")).into_obj()
});
/// The `Coe (TSyntax k) (TSyntax ``inline)` and `Coe (TSyntax k) (TSyntax ``block)` instances.
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_22",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_21",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_20",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_19",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_18",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_17",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_16",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_15",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_14",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_13",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_12",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_11",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_10",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_9",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_8",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_7",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_6",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_5",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_4",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_3",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_2",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean_1",
    module = "Lean.DocString.Syntax"
)]
#[lean_obj::lean_export(
    "Lean.Doc.instCoeTSyntaxConsSyntaxNodeKindMkStr5NilMkStr4_lean",
    module = "Lean.DocString.Syntax"
)]
pub fn inst_coe_t_syntax() -> Obj {
    COE_ID.get().clone()
}
/// `instance : Coe VersoDocument (TSyntaxArray ``Parser.block)`: `getVersoBlocks`.
#[lean_obj::lean_export(
    "Lean.Doc.instCoeVersoDocumentTSyntaxArrayConsSyntaxNodeKindMkStr4Nil",
    module = "Lean.DocString.Syntax"
)]
pub fn inst_coe_verso_document() -> Obj {
    get_verso_blocks_pap().into_obj()
}

/// The entries' signatures (owned arguments, as Lean passes them).
pub mod entries {
    use super::*;

    /// `atomOf s`.
    #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.atomOf")]
    pub fn atom_of(lit: LString) -> Parser {
        super::atom_of(lit)
    }
    /// `charRun ch`.
    #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.charRun", boxed)]
    pub fn char_run(ch: char) -> Parser {
        super::char_run(ch as u32)
    }
    /// `runLength stx`.
    #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.runLength", boxed)]
    pub fn run_length(stx: &Syntax) -> lean_types::Option<Nat> {
        match super::run_length(stx) {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        }
    }
    /// `matchingDelimiterLengths delim ch contents c s`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.matchingDelimiterLengths",
        boxed
    )]
    pub fn matching_delimiter_lengths(
        delim: Parser,
        ch: char,
        contents: Parser,
        c: ParserContext,
        st: ParserState,
    ) -> ParserState {
        super::matching_delimiter_lengths(&delim, ch as u32, &contents, &c, st)
    }
    /// `listItemQuot marker c s`.
    #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.listItemQuot")]
    pub fn list_item_quot(marker: Parser, c: ParserContext, st: ParserState) -> ParserState {
        super::list_item_quot(&marker, &c, st)
    }

    macro_rules! quot_entries {
        ($($(#[$name_lean:meta])* $name:ident),* $(,)?) => {
            $(
                #[doc = concat!("`", stringify!($name), "` (a `ParserFn`).")]
                $(#[$name_lean])* pub fn $name(c: ParserContext, st: ParserState) -> ParserState {
                    super::$name(&c, st)
                }
            )*
        };
    }
    quot_entries!(
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.inlineQuot")]
        inline_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.textQuot")]
        text_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.emphQuot")]
        emph_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.boldQuot")]
        bold_quot,
        #[lean_obj::lean_export(
            "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.displayMathQuot"
        )]
        display_math_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.inlineMathQuot")]
        inline_math_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.mathQuot")]
        math_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.linkQuot")]
        link_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.imageQuot")]
        image_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.footnoteQuot")]
        footnote_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.linebreakQuot")]
        linebreak_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.roleQuot")]
        role_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.blockQuot")]
        block_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.paraQuot")]
        para_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.descItemQuot")]
        desc_item_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.ulQuot")]
        ul_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.olQuot")]
        ol_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.dlQuot")]
        dl_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.blockquoteQuot")]
        blockquote_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.codeblockQuot")]
        codeblock_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.directiveQuot")]
        directive_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.headerQuot")]
        header_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.linkRefQuot")]
        link_ref_quot,
        #[lean_obj::lean_export(
            "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.footnoteRefQuot"
        )]
        footnote_ref_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.metadataQuot")]
        metadata_quot,
        #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.commandQuot")]
        command_quot,
    );
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.escapeVersoImageAlt._closed_0._boxed_const_1", module = "Lean.DocString.Syntax")] pub c_l_lean_doc_escapeversoimagealt_closed_0_boxed_const_1 "Lean.Doc.escapeVersoImageAlt._closed_0._boxed_const_1" = { let x_1 = 93u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.escapeVersoLinkUrl._closed_0._boxed_const_1", module = "Lean.DocString.Syntax")] pub c_l_lean_doc_escapeversolinkurl_closed_0_boxed_const_1 "Lean.Doc.escapeVersoLinkUrl._closed_0._boxed_const_1" = { let x_1 = 41u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.boldQuot._boxed_const_1", module = "Lean.DocString.Syntax")] pub c_l_private_lean_docstring_syntax_0_lean_doc_parser_boldquot_boxed_const_1 "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.boldQuot._boxed_const_1" = {
        let x_1 = 42u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.emphQuot._boxed_const_1", module = "Lean.DocString.Syntax")] pub c_l_private_lean_docstring_syntax_0_lean_doc_parser_emphquot_boxed_const_1 "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.emphQuot._boxed_const_1" = {
        let x_1 = 95u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.inlineCode._lam_2._closed_3._boxed_const_1", module = "Lean.DocString.Syntax")] pub c_l_private_lean_docstring_syntax_0_lean_doc_parser_inlinecode_lam_2_closed_3_boxed_const_1 "_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.inlineCode._lam_2._closed_3._boxed_const_1" = {
        let x_1 = 96u32;
        boxed(x_1 as usize)
    } }
}
