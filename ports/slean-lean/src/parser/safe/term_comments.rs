//! Port of the comment-body parser function of Lean v4.35.0's `src/Lean/Parser/Term.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on lean-obj's safe API: `versoCommentBodyFn`,
//! which parses a documentation comment's text as Verso markup and its closing delimiter.

use super::basic::finish_comment_block;
use super::types::*;
use lean_obj::Value;
use lean_obj::closure::Closure;
use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;

/// `Doc.Parser.ignoreFn (chFn '-' >> chFn '/')`: the closing `-/`, nothing pushed.
fn closer_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let dash_slash = Closure::from_fn(2, |a| {
        let c = ParserContext::cast_ref(&a[0]);
        let s = ParserState::from_obj(a[1].clone());
        let s = super::basic::ch_fn('-' as u32, false, c, s);
        if has_error(&s) {
            return s.into_obj();
        }
        super::basic::ch_fn('/' as u32, false, c, s).into_obj()
    });
    super::doc::ignore_fn(&dash_slash, c, s)
}

/// `versoCommentBodyFn c s` (src/Lean/Parser/Term.lean): a documentation comment's text parsed as
/// a Verso document bounded by the comment (its block context from `BlockCtxt.forDocString`). When
/// that reports any error (the state's recovered ones included) or stops short of the closer, the
/// text is one atom under `Lean.Doc.Syntax.parseFailure` and the recovered errors are cleared: the
/// errors are reported when the docstring is parsed again. Then the closer, as a raw token with
/// its trailing whitespace.
pub fn verso_comment_body_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let ic = input_of(c);
    let start_pos = s.pos().clone();
    let s = finish_comment_block(true, 1, c, s);
    if has_error(&s) {
        return s;
    }
    let ini_sz = state_stack_size(&s);
    let comment_end = state_pos(&s);
    let raw_end = ic.input_string().as_str().len();
    let end_pos = pos(input_prev(ic, input_prev(ic, comment_end)).min(raw_end));
    let c2 = super::entries::parser_context_set_end_pos(c.clone(), end_pos.clone());
    let block = super::doc::block_ctxt_for_doc_string(ic.file_map(), &start_pos, &end_pos);
    let s = super::doc::document_fn(&block, &c2, s.with_pos(start_pos.clone()));
    let s = if !all_errors(&s).is_empty() || !input_at_end(input_of(&c2), state_pos(&s)) {
        let s = restore(s, ini_sz, end_pos.clone());
        let info = SourceInfo::original(
            mk_empty_substring_at(ic, &start_pos),
            start_pos.clone(),
            mk_empty_substring_at(ic, &end_pos),
            end_pos.clone(),
        );
        let s = push_syntax(
            s,
            Syntax::atom(info, input_extract(ic, &start_pos, &end_pos)),
        );
        let s = mk_node(
            s,
            crate::core::rt::names::name(&["Lean", "Doc", "Syntax", "parseFailure"]),
            ini_sz,
        );
        s.with_recovered_errors(lean_obj::LArray::new())
    } else {
        s
    };
    let closer = Closure::from_fn(2, |a| {
        closer_fn(
            ParserContext::cast_ref(&a[0]),
            ParserState::from_obj(a[1].clone()),
        )
        .into_obj()
    });
    super::basic::raw_fn(&closer, true, c, s)
}

/// `versoCommentBodyFn`, as exported.
#[lean_obj::lean_export("Lean.Parser.Command.versoCommentBodyFn")]
pub fn verso_comment_body_fn_entry(c: ParserContext, s: ParserState) -> ParserState {
    verso_comment_body_fn(&c, s)
}
