//! Port of Lean v4.36.0's `src/Lean/Parser/Term.lean` (Copyright Microsoft Corporation, Apache
//! 2.0). The parsers, their formatters and parenthesizers, the closed terms and the initializers
//! are generated from the module's IR (`cargo xtask parsers-gen`, gen/term.rs); this file holds the
//! functions with control flow, ported from the source: the documentation comment parsers
//! (`docCommentOpen`, `docCommentCloseFn`, `versoCommentBodyFn`, `commentBodyFn`), `dropParens`,
//! `isIdent` and `isIdentOrDotIdentOrProj`, and the module initializer.

use crate::ext::*;
use crate::parser::basic::*;
use crate::parser::types::*;
use lean_abi::init::prelude::{Name, PosRaw, SourceInfo, SourceInfoView, Syntax, SyntaxView};
use lean_abi::lean::parser::types::*;
use lean_abi::{Handle, Str};
use slean_rt::lean::*;

#[path = "../gen/term.rs"]
mod generated;

pub(crate) const MODULE: &str = "Lean.Parser.Term";

unsafe extern "C" {
    fn l_Lean_Doc_Parser_documentFn(block_ctx: O, c: O, s: O) -> O;
    fn l_Lean_Doc_Parser_BlockCtxt_forDocString(
        text: O,
        open_pos: O,
        start_pos: O,
        end_pos: O,
    ) -> O;
    fn l_Lean_Syntax_isAntiquot(stx: O) -> u8;
    fn l_Lean_Syntax_matchesIdent(stx: O, id: O) -> u8;
    fn l_Lean_Syntax_getPos_x3f(stx: O, canonical_only: u8) -> O;
    fn l_Lean_Syntax_isOfKind(stx: O, k: O) -> u8;
    fn l_Lean_Syntax_getArg(stx: O, i: O) -> O;
    static l_Lean_Doc_parseFailureKind: O;
}

// ---------------------------------------------------------------------------------------------
// Documentation comments

/// `docCommentOpen sym`'s function.
pub fn doc_comment_open_fn(sym: &Str, c: &ParserContext, s: ParserState) -> ParserState {
    let start_pos = s.pos_val();
    let s = symbol_fn_of(sym).run(c, s);
    if s.has_error() {
        return s;
    }
    let back = s.stx_stack().back();
    let SyntaxView::Atom { info, .. } = back.view() else {
        return s;
    };
    let SourceInfoView::Original { trailing, .. } = info.view() else {
        return s;
    };
    // The token's trailing whitespace only needs to be cut when a comment follows the delimiter.
    let text = substring_to_str(trailing);
    if text.as_str().chars().all(|ch| is_whitespace(ch as u32)) {
        return s;
    }
    // The whitespace here is a prefix of what the token's own scan accepted, so a tab or an
    // isolated carriage return has already been reported.
    let stop_pos = start_pos + sym.as_str().len();
    let s = take_while_fn(CharPred::Rust(is_whitespace), c, s.with_pos(pos(stop_pos)));
    let info = SourceInfo::original(
        mk_empty_substring_at(c, start_pos),
        pos(start_pos),
        c.input().substring(pos(stop_pos), s.pos().clone()),
        pos(stop_pos),
    );
    s.pop_syntax().push_syntax(Syntax::atom(info, sym.clone()))
}

unsafe extern "C" fn doc_comment_open_fn_c(sym: O, c: O, s: O) -> O {
    unsafe {
        let (sym, c) = (Str::from_raw(sym), ParserContext::from_raw(c));
        doc_comment_open_fn(&sym, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `docCommentOpen sym`.
pub fn doc_comment_open(sym: &Str) -> Parser {
    Parser::mk(
        symbol_info(sym),
        parser_fn(
            doc_comment_open_fn_c as *const (),
            vec![sym.clone().into_raw()],
        ),
    )
}

/// `docCommentCloseFn c s`: the closing delimiter, which `finishCommentBlock` has already matched,
/// with the whitespace after it.
pub fn doc_comment_close_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let closer_pos = s.pos_val();
    let stop_pos = closer_pos + 2;
    let s = whitespace(c, s.with_pos(pos(stop_pos)));
    let info = SourceInfo::original(
        mk_empty_substring_at(c, closer_pos),
        pos(closer_pos),
        c.input().substring(pos(stop_pos), s.pos().clone()),
        pos(stop_pos),
    );
    s.push_syntax(Syntax::atom(info, Str::new("-/")))
}

/// `versoCommentBodyFn c s`.
pub fn verso_comment_body_fn(c: &ParserContext, s: ParserState) -> ParserState {
    // The opening `/--` or `/-!` is the token on the stack, and its trailing whitespace reaches the
    // content where this parser starts.
    let open_pos = if s.stx_stack().size() == 0 {
        None
    } else {
        let back = s.stx_stack().back();
        let p = unsafe {
            lean_abi::Option::<PosRaw>::from_raw(l_Lean_Syntax_getPos_x3f(back.as_raw(), 0))
        };
        p.get().cloned()
    };
    let Some(open_pos) = open_pos else {
        return s.mk_error(Str::new(
            "internal error: expected the documentation comment's opening delimiter",
        ));
    };
    let start_pos = s.pos().clone();
    let s = finish_comment_block(true, 1, c, s);
    if s.has_error() {
        return s;
    }
    let ini_sz = s.stack_size();
    let comment_end_pos = s.pos().clone();
    let input = c.input();
    let end_pos = input.prev(&input.prev(&comment_end_pos));
    let raw_end = pos(input.input_string().as_str().len());
    let end_pos = if end_pos.nat_le(&raw_end) {
        end_pos
    } else {
        raw_end
    };
    let c2 = set_end_pos(c.clone(), end_pos.clone());
    let block_ctx = unsafe {
        l_Lean_Doc_Parser_BlockCtxt_forDocString(
            input.file_map().clone().into_raw(),
            open_pos.as_raw(),
            start_pos.clone().into_raw(),
            end_pos.clone().into_raw(),
        )
    };
    // The docstring parses with no recovered errors. This makes it easy to know that the recovered
    // errors in the end are due to the docstring.
    let ini_errs = s.recovered_errors().clone();
    let s = s
        .with_recovered_errors(lean_abi::Array::empty())
        .with_pos(start_pos.clone());
    let s = unsafe {
        ParserState::from_raw(l_Lean_Doc_Parser_documentFn(
            block_ctx,
            c2.clone().into_raw(),
            s.into_raw(),
        ))
    };
    let s = if s.has_error() || !s.recovered_errors().is_empty() || !c2.input().at_end(s.pos()) {
        // Docstring parsing must always succeed, or else later error messages are atrocious! At
        // this stage, we push an indication of the failure; the failing case is re-parsed and the
        // errors are reported when adding docstrings.
        let s = s.restore(ini_sz, end_pos.clone());
        let leading = mk_empty_substring_at(c, start_pos.val());
        let trailing = mk_empty_substring_at(c, end_pos.val());
        let text = input.extract(&start_pos, &end_pos);
        let s = s.push_syntax(Syntax::atom(
            SourceInfo::original(leading, start_pos, trailing, end_pos),
            text,
        ));
        let k: Name = unsafe { borrowed(l_Lean_Doc_parseFailureKind) };
        s.mk_node(k, ini_sz)
    } else {
        s
    };
    // A docstring's own errors are reported when it is re-parsed, so we only restore the initial
    // errors.
    let s = s.with_recovered_errors(ini_errs);
    doc_comment_close_fn(c, s)
}

/// `commentBodyFn c s`: the text of a documentation comment that is not read as Verso markup,
/// then its closing delimiter.
pub fn comment_body_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let start_pos = s.pos_val();
    let s = finish_comment_block(true, 1, c, s);
    if s.has_error() {
        return s;
    }
    let input = c.input();
    let closer_pos = input.prev(&input.prev(s.pos())).val();
    let mut text_end = closer_pos;
    while text_end > start_pos {
        let prev = input.prev(&pos(text_end));
        let ch = input.get(&prev);
        if ch == b' ' as u32 || ch == b'\n' as u32 {
            text_end = prev.val();
        } else {
            break;
        }
    }
    let info = SourceInfo::original(
        mk_empty_substring_at(c, start_pos),
        pos(start_pos),
        input.substring(pos(text_end), pos(closer_pos)),
        pos(text_end),
    );
    let s = s.push_syntax(Syntax::atom(
        info,
        input.extract(&pos(start_pos), &pos(text_end)),
    ));
    doc_comment_close_fn(c, s.with_pos(pos(closer_pos)))
}

// ---------------------------------------------------------------------------------------------
// Syntax predicates

/// The kinds the predicates test, set up by the initializer.
static mut KINDS: [O; 5] = [core::ptr::null_mut(); 5];
const PAREN: usize = 0;
const HYGIENIC_LPAREN: usize = 1;
const HYGIENE_INFO: usize = 2;
const DOT_IDENT: usize = 3;
const PROJ: usize = 4;

fn kind_is(stx: O, k: usize) -> bool {
    unsafe {
        lean_inc(stx);
        l_Lean_Syntax_isOfKind(stx, KINDS[k]) != 0
    }
}

fn arg(stx: O, i: usize) -> O {
    unsafe { l_Lean_Syntax_getArg(stx, lean_box(i)) }
}

/// `dropParens stx`: strips leading `paren` wrappers (the quotation pattern `(($stx))`).
pub unsafe fn drop_parens(stx: O) -> O {
    unsafe {
        let mut stx = stx;
        loop {
            if !kind_is(stx, PAREN) {
                return stx;
            }
            let lparen = arg(stx, 0);
            let ok = kind_is(lparen, HYGIENIC_LPAREN) && {
                let info = arg(lparen, 1);
                let ok = kind_is(info, HYGIENE_INFO) && {
                    let id = arg(info, 0);
                    let ok = l_Lean_Syntax_matchesIdent(id, lean_box(0)) != 0;
                    lean_dec(id);
                    ok
                };
                lean_dec(info);
                ok
            };
            lean_dec(lparen);
            if !ok {
                return stx;
            }
            let inner = arg(stx, 1);
            lean_dec(stx);
            stx = inner;
        }
    }
}

/// `isIdent stx`: antiquotations are allowed where an identifier is expected.
pub fn is_ident(stx: &Syntax) -> bool {
    (unsafe { l_Lean_Syntax_isAntiquot(stx.as_raw()) != 0 })
        || matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `isIdentOrDotIdentOrProj stx`.
pub fn is_ident_or_dot_ident_or_proj(stx: &Syntax) -> bool {
    is_ident(stx) || kind_is(stx.as_raw(), DOT_IDENT) || kind_is(stx.as_raw(), PROJ)
}

// ---------------------------------------------------------------------------------------------
// C entry points

macro_rules! entry {
    ($name:literal, fn $sym:ident($($a:ident : $t:ty),*) -> $r:ty, owned [$($o:ident),*], $body:expr) => {
        slean_leanobj::entry!(MODULE, $name, fn $sym($($a: $t),*) -> $r, owned [$($o),*], $body);
    };
}

entry!("Lean.Parser.Command.docCommentOpen", fn l_Lean_Parser_Command_docCommentOpen(sym: O) -> O, owned [sym],
    doc_comment_open(&Str::from_raw(sym)).into_raw());
entry!("Lean.Parser.Command.docCommentCloseFn", fn l_Lean_Parser_Command_docCommentCloseFn(c: O, s: O) -> O, owned [c, s],
    doc_comment_close_fn(&ParserContext::from_raw(c), ParserState::from_raw(s)).into_raw());
entry!("Lean.Parser.Command.versoCommentBodyFn", fn l_Lean_Parser_Command_versoCommentBodyFn(c: O, s: O) -> O, owned [c, s],
    verso_comment_body_fn(&ParserContext::from_raw(c), ParserState::from_raw(s)).into_raw());
entry!("Lean.Parser.Command.commentBodyFn", fn l_Lean_Parser_Command_commentBodyFn(c: O, s: O) -> O, owned [c, s],
    comment_body_fn(&ParserContext::from_raw(c), ParserState::from_raw(s)).into_raw());
entry!("Lean.Parser.Term.dropParens", fn l_Lean_Parser_Term_dropParens(stx: O) -> O, owned [stx], drop_parens(stx));
entry!("Lean.Parser.Term.isIdent", fn l_Lean_Parser_Term_isIdent(stx: O) -> u8, owned [],
    is_ident(view::<Syntax>(&stx)) as u8);
entry!("Lean.Parser.Term.isIdentOrDotIdentOrProj", fn l_Lean_Parser_Term_isIdentOrDotIdentOrProj(stx: O) -> u8, owned [stx],
    { let r = is_ident_or_dot_ident_or_proj(view::<Syntax>(&stx)) as u8; lean_dec(stx); r });

/// Sets up the kinds the predicates test.
unsafe fn init_kinds() {
    unsafe {
        let names: [Name; 5] = [
            Name::of(&["Lean", "Parser", "Term", "paren"]),
            Name::of(&["Lean", "Parser", "Term", "hygienicLParen"]),
            Name::of(&["hygieneInfo"]),
            Name::of(&["Lean", "Parser", "Term", "dotIdent"]),
            Name::of(&["Lean", "Parser", "Term", "proj"]),
        ];
        for (i, n) in names.into_iter().enumerate() {
            let o = n.into_raw();
            lean_mark_persistent(o);
            KINDS[i] = o;
        }
    }
}

/// The hand-written part of the initializer, run first by the generated one.
pub(crate) unsafe fn init_hand() {
    unsafe { init_kinds() }
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = generated::entry_points();
    v.extend([
        l_Lean_Parser_Command_docCommentOpen as *const (),
        l_Lean_Parser_Command_docCommentCloseFn as *const (),
        l_Lean_Parser_Command_versoCommentBodyFn as *const (),
        l_Lean_Parser_Command_commentBodyFn as *const (),
        l_Lean_Parser_Term_dropParens as *const (),
        l_Lean_Parser_Term_isIdent as *const (),
        l_Lean_Parser_Term_isIdentOrDotIdentOrProj as *const (),
        generated::runtime_initialize_Lean_Parser_Term as *const (),
        generated::meta_initialize_Lean_Parser_Term as *const (),
        generated::initialize_Lean_Parser_Term as *const (),
    ]);
    v
}
