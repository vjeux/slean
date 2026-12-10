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
    pub fn doc_comment_close_fn(c: ParserContext, s: ParserState) -> ParserState {
        super::doc_comment_close_fn(&c, s)
    }
    /// `Lean.Parser.Command.commentBodyFn`.
    pub fn comment_body_fn(c: ParserContext, s: ParserState) -> ParserState {
        super::comment_body_fn(&c, s)
    }
}
