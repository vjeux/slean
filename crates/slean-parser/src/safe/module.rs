//! Port of Lean v4.36.0's `src/Lean/Parser/Module.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: the command loop's parsing step (`parseCommand`) and its helpers.
//! `parseHeader`, `topLevelCommandParserFn` and the test drivers stay compiled.

#![forbid(unsafe_code)]

use super::basic as b;
use super::types::*;
use lean_obj::{LString, Nat};
use lean_types::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoApi, SourceInfoView, SubstringRaw, SubstringRawApi, Syntax,
    SyntaxApi,
};
use lean_types::lean::data::trie::Trie;
use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageLog, MessageSeverity};
use lean_types::lean::parser::module::{ModuleParserState, ModuleParserStateApi};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// `Module.updateTokens tokens`: the header's tokens added.
pub fn update_tokens(tokens: Trie<LString>) -> Trie<LString> {
    use lean_types::init::prelude::ExceptView;
    let header = lean_calls::lean::parser::module::syntax::HEADER
        .get()
        .clone();
    match lean_calls::lean::parser::extension::add_parser_tokens(tokens, header.info().clone())
        .view()
    {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { .. } => panic!("unreachable code has been reached"),
    }
}

/// `mkErrorMessage.lastTrailing s`: the trailing whitespace of the last syntax on the stack with
/// original info.
fn last_trailing(stack: &SyntaxStack) -> Option<SubstringRaw> {
    (0..stack_size(stack)).rev().find_map(|i| {
        let info = lean_calls::init::meta::defs::get_tail_info(&stack_get(stack, i));
        match info.view() {
            SourceInfoView::Original { trailing, .. } => Some(trailing.clone()),
            _ => None,
        }
    })
}

/// `mkErrorMessage c pos stk e`.
pub fn mk_error_message(
    c: &InputContext,
    pos: &PosRaw,
    stk: &SyntaxStack,
    e: &Error,
) -> BaseMessage<lean_types::lean::message::MessageData> {
    use lean_types::init::prelude::SyntaxView;
    use lean_types::lean::syntax::RangeApi;
    let mut pos = pos.clone();
    let mut end_pos: Option<PosRaw> = None;
    let mut e = e.clone();
    let tk = e.unexpected_tk().clone();
    if !matches!(tk.view(), SyntaxView::Missing) {
        // calculate error parts too costly to do eagerly
        if let Some(r) = lean_calls::lean::syntax::syntax_get_range_q(&tk, false).get() {
            pos = r.start().clone();
            end_pos = Some(r.stop().clone());
        }
        let unexpected = match tk.view() {
            SyntaxView::Ident { .. } => "unexpected identifier".to_string(),
            SyntaxView::Atom { val, .. } => format!("unexpected token '{}'", val.as_str()),
            _ => "unexpected token".to_string(),
        };
        e = e.with_unexpected(LString::new(&unexpected));
        // if there is an unexpected token, include preceding whitespace as well as the expected
        // token could be inserted at any of these places to fix the error; see tests/lean/1971.lean
        if let Some(trailing) = last_trailing(stk)
            && trailing.stop_pos().byte_idx() == pos.byte_idx()
        {
            pos = trailing.start_pos().clone();
        }
    }
    let to_position =
        |p: &PosRaw| lean_calls::lean::data::position::to_position(c.file_map().clone(), p);
    BaseMessage::mk(
        c.file_name().clone(),
        to_position(&pos),
        match end_pos {
            Some(p) => LOption::some(to_position(&p)),
            None => LOption::none(),
        },
        true,
        MessageSeverity::Error,
        false,
        LString::new(""),
        lean_calls::lean::message::string_to_message_data(LString::new(&error_to_string(&e))),
    )
}

/// `setStartOfFileLeading stx`: the leading whitespace of the head token extended to the start of
/// the file, and whether there was such a token.
pub fn set_start_of_file_leading(stx: Syntax) -> (Syntax, bool) {
    let Some(info) = lean_calls::init::prelude::get_head_info_q(&stx)
        .get()
        .cloned()
    else {
        return (stx, false);
    };
    let SourceInfoView::Original {
        leading,
        pos: p,
        trailing,
        end_pos,
    } = info.view()
    else {
        return (stx, false);
    };
    let leading = leading.clone().with_start_pos(pos(0));
    let info = SourceInfo::original(leading, p.clone(), trailing.clone(), end_pos.clone());
    (lean_calls::init::meta::defs::set_head_info(stx, info), true)
}

/// `mkEOI inputCtx pos`.
fn mk_eoi(c: &InputContext, p: &PosRaw) -> Syntax {
    let i = pos_usize(p);
    let empty_at = input_substring(c, i, i);
    let atom = Syntax::atom(
        SourceInfo::original(empty_at.clone(), p.clone(), empty_at, p.clone()),
        LString::new(""),
    );
    let k = b::name(&["Lean", "Parser", "Command", "eoi"]);
    Syntax::node(SourceInfo::none(), k, lean_obj::LArray::new().push(atom))
}

/// `isTerminalCommand s`.
pub fn is_terminal_command(s: &Syntax) -> bool {
    ["exit", "import", "eoi"]
        .iter()
        .any(|k| b::is_of_kind(s, &b::name(&["Lean", "Parser", "Command", k])))
}

/// The state `{ cache := initCacheForInput inputCtx.inputString, pos }`.
fn initial_state(c: &InputContext, p: PosRaw) -> ParserState {
    ParserState::mk(
        stack_empty(),
        Nat::small(0),
        p,
        init_cache_for_input(c.input_string()),
        LOption::none(),
        lean_obj::LArray::new(),
    )
}

/// The parser context of `ParserFn.run inputCtx pmctx tokens`.
fn run_context(
    c: &InputContext,
    pmctx: &ParserModuleContext,
    tokens: Trie<LString>,
) -> ParserContext {
    let cc = CacheableParserContext::mk(
        Nat::small(0),
        Nat::small(0),
        false,
        LOption::none(),
        lean_obj::LArray::new(),
    );
    ParserContext::mk(ParserContextCore::mk(c.clone(), pmctx.clone(), cc, tokens))
}

/// `consumeInput inputCtx pmctx pos`: the position after the next token, or one byte on.
fn consume_input(c: &InputContext, pmctx: &ParserModuleContext, p: &PosRaw) -> PosRaw {
    let tokens = lean_calls::lean::parser::extension::get_token_table(pmctx.env().clone());
    let ctx = run_context(c, pmctx, tokens);
    let s = b::token_fn(&List::nil(), &ctx, initial_state(c, p.clone()));
    match s.error_msg().get() {
        Some(_) => pos(pos_usize(p) + 1),
        None => s.pos().clone(),
    }
}

/// `parseCommand inputCtx pmctx mps messages`.
pub fn parse_command(
    c: &InputContext,
    pmctx: &ParserModuleContext,
    mps: &ModuleParserState,
    messages: MessageLog,
) -> (Syntax, ModuleParserState, MessageLog) {
    let mut p = mps.pos().clone();
    let mut recovering = mps.recovering();
    let mut messages = messages;
    let stx: Syntax;
    loop {
        if input_at_end(c, pos_usize(&p)) {
            stx = mk_eoi(c, &p);
            break;
        }
        let p0 = p.clone();
        let tokens = lean_calls::lean::parser::extension::get_token_table(pmctx.env().clone());
        let ctx = run_context(c, pmctx, tokens);
        // `andthenFn whitespace topLevelCommandParserFn`
        let s = b::whitespace(&ctx, initial_state(c, p.clone()));
        let s = if has_error(&s) {
            s
        } else {
            lean_calls::lean::parser::module::top_level_command_parser_fn(ctx.clone(), s)
        };
        for r in s.recovered_errors().iter() {
            let r: &Prod<PosRaw, Prod<SyntaxStack, Error>> = r;
            let m = mk_error_message(c, r.fst(), r.snd().fst(), r.snd().snd());
            messages = lean_calls::lean::message::add(m, messages);
        }
        p = s.pos().clone();
        if recovering
            && state_stack_size(&s) != 0
            && lean_calls::lean::syntax::is_antiquot(&stack_back(s.stx_stack()))
        {
            continue;
        }
        match s.error_msg().get() {
            None => {
                stx = stack_back(s.stx_stack());
                recovering = false;
                break;
            }
            Some(error_msg) => {
                if p.byte_idx() == p0.byte_idx() {
                    p = consume_input(c, pmctx, &p);
                }
                // We ignore commands where `getPos?` is none. This happens only on commands that
                // have a prefix comprised of optional elements. For example, unification hints
                // start with `optional («scoped» <|> «local»)`. We claim a syntactically incorrect
                // command containing no token or identifier is irrelevant for intellisense and
                // should be ignored.
                let ignore = state_stack_size(&s) == 0
                    || lean_calls::init::prelude::syntax_get_pos_q(
                        &stack_back(s.stx_stack()),
                        false,
                    )
                    .get()
                    .is_none();
                if !(recovering && ignore) {
                    let m = mk_error_message(c, s.pos(), s.stx_stack(), error_msg);
                    messages = lean_calls::lean::message::add(m, messages);
                }
                recovering = true;
                if ignore {
                    continue;
                }
                stx = stack_back(s.stx_stack());
                break;
            }
        }
    }
    let stx = if mps.has_leading() {
        set_start_of_file_leading(stx).0
    } else {
        stx
    };
    (stx, ModuleParserState::mk(p, recovering, false), messages)
}

/// The kind name of a module node, for callers outside.
pub fn module_kind() -> Name {
    b::name(&["Lean", "Parser", "Module", "module"])
}
