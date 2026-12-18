//! Port of the comment-body parser functions of Lean v4.36.0's `src/Lean/Parser/Term.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on lean-obj's safe API: `docCommentCloseFn` and
//! `commentBodyFn`, which parse a documentation comment's text and its closing delimiter.

use super::basic::{finish_comment_block, whitespace};
use super::types::*;
use lean_obj::LString;
use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;

/// `docCommentCloseFn c s`: the closing `-/` (already matched by `finishCommentBlock`) at the
/// current position, with the whitespace after it.
pub fn doc_comment_close_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let ic = input_of(c);
    let closer_pos = state_pos(&s);
    let stop_pos = closer_pos + "-/".len();
    let s = whitespace(c, set_pos(s, stop_pos));
    let info = SourceInfo::original(
        mk_empty_substring_at(ic, closer_pos),
        pos(closer_pos),
        input_substring(ic, stop_pos, state_pos(&s)),
        pos(stop_pos),
    );
    push_syntax(s, Syntax::atom(info, LString::new("-/")))
}

/// `commentBodyFn c s`: the text of a documentation comment not read as Verso markup (one atom
/// whose trailing whitespace is the spaces and newlines before the closer), then the closer.
pub fn comment_body_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let ic = input_of(c);
    let start_pos = state_pos(&s);
    let s = finish_comment_block(true, 1, c, s);
    if has_error(&s) {
        return s;
    }
    let closer_pos = input_prev(ic, input_prev(ic, state_pos(&s)));
    let mut text_end = closer_pos;
    while text_end > start_pos {
        let prev = input_prev(ic, text_end);
        let ch = input_get(ic, prev);
        if ch == ' ' as u32 || ch == '\n' as u32 {
            text_end = prev;
        } else {
            break;
        }
    }
    let info = SourceInfo::original(
        mk_empty_substring_at(ic, start_pos),
        pos(start_pos),
        input_substring(ic, text_end, closer_pos),
        pos(text_end),
    );
    let s = push_syntax(
        s,
        Syntax::atom(info, input_extract(ic, start_pos, text_end)),
    );
    doc_comment_close_fn(c, set_pos(s, closer_pos))
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `Lean.Parser.Command.docCommentCloseFn`.
    #[lean_obj::lean_export("Lean.Parser.Command.docCommentCloseFn")]
    pub fn doc_comment_close_fn(c: ParserContext, s: ParserState) -> ParserState {
        super::doc_comment_close_fn(&c, s)
    }
    /// `Lean.Parser.Command.commentBodyFn`.
    #[lean_obj::lean_export("Lean.Parser.Command.commentBodyFn")]
    pub fn comment_body_fn(c: ParserContext, s: ParserState) -> ParserState {
        super::comment_body_fn(&c, s)
    }
}

/// `versoCommentBodyFn c s` (src/Lean/Parser/Term.lean): a documentation comment's text parsed as
/// a Verso document (bounded by the comment), or one atom of the text under
/// `Doc.parseFailureKind` when it does not parse (its errors are reported when the docstring is
/// re-parsed), then the closer; the initial recovered errors are kept.
pub fn verso_comment_body_fn(c: &ParserContext, s: ParserState) -> ParserState {
    lean_obj::import! {
        fn verso_comment_body_fn_v435(c: ParserContext, s: ParserState) -> ParserState =
            "slean_lean_l_Lean_Parser_Command_versoCommentBodyFn";
    }
    return verso_comment_body_fn_v435(c.clone(), s);

    use super::basic as b;
    let ic = input_of(c);
    // the opening `/--` or `/-!` is the token on the stack
    let open_pos = if state_stack_size(&s) == 0 {
        None
    } else {
        slean_init::core_data::init::prelude::syntax_get_pos_q(&stack_back(s.stx_stack()), false)
            .get()
            .map(pos_usize)
    };
    let Some(open_pos) = open_pos else {
        return mk_error(
            s,
            "internal error: expected the documentation comment's opening delimiter",
        );
    };
    let start_pos = state_pos(&s);
    let s = finish_comment_block(true, 1, c, s);
    if has_error(&s) {
        return s;
    }
    let ini_sz = state_stack_size(&s);
    let comment_end = state_pos(&s);
    let raw_end = ic.input_string().as_str().len();
    let end_pos = input_prev(ic, input_prev(ic, comment_end)).min(raw_end);
    let c2 = super::entries::parser_context_set_end_pos(c.clone(), pos(end_pos));
    let block = super::doc::block_ctxt_for_doc_string(ic.file_map(), open_pos, start_pos, end_pos);
    // parsed with no recovered errors, so those left are the docstring's
    let ini_errs = s.recovered_errors().clone();
    let s = set_pos(s.with_recovered_errors(lean_obj::LArray::new()), start_pos);
    let s = super::doc::document_fn(&block, &c2, s);
    let s = if s.error_msg().get().is_some()
        || !s.recovered_errors().is_empty()
        || !input_at_end(input_of(&c2), state_pos(&s))
    {
        let s = restore(s, ini_sz, end_pos);
        let info = SourceInfo::original(
            mk_empty_substring_at(ic, start_pos),
            pos(start_pos),
            mk_empty_substring_at(ic, end_pos),
            pos(end_pos),
        );
        let s = push_syntax(s, Syntax::atom(info, input_extract(ic, start_pos, end_pos)));
        mk_node(
            s,
            b::name(&["Lean", "Doc", "Parser", "parseFailure"]),
            ini_sz,
        )
    } else {
        s
    };
    doc_comment_close_fn(c, s.with_recovered_errors(ini_errs))
}

/// `versoCommentBodyFn`, as exported.
#[lean_obj::lean_export("Lean.Parser.Command.versoCommentBodyFn")]
pub fn verso_comment_body_fn_entry(c: ParserContext, s: ParserState) -> ParserState {
    verso_comment_body_fn(&c, s)
}
