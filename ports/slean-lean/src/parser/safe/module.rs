//! Port of Lean v4.37.0's `src/Lean/Parser/Module.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: the module header (`parseHeader`), the command loop's parsing step
//! (`parseCommand`), their helpers and the test drivers. `topLevelCommandParserFn` is
//! `super::extension`'s.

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
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// `Module.updateTokens tokens`: the header's tokens added.
pub fn update_tokens(tokens: Trie<LString>) -> Trie<LString> {
    use lean_types::init::prelude::ExceptView;
    let header = crate::lean_globals::lean::parser::module::syntax::HEADER
        .get()
        .clone();
    match crate::parser::safe::entries2::add_parser_tokens(tokens, header.info().clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { .. } => panic!("unreachable code has been reached"),
    }
}

/// `mkErrorMessage.lastTrailing s`: the trailing whitespace of the last syntax on the stack with
/// original info.
fn last_trailing(stack: &SyntaxStack) -> Option<SubstringRaw> {
    (0..stack_size(stack)).rev().find_map(|i| {
        let info =
            slean_init::core_data::init::meta::defs::syntax_get_tail_info(&stack_get(stack, i));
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
        if let Some(r) = crate::data::vocab::syntax::get_range_q(&tk, false).get() {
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
        |p: &PosRaw| crate::data::data::position::to_position(c.file_map().clone(), p);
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
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            &error_to_string(&e),
        )),
    )
}

/// `setLeadingStart stx startPos`: the leading whitespace of the head token extended back to
/// `startPos`, and whether there was such a token.
pub fn set_leading_start(stx: Syntax, start_pos: PosRaw) -> (Syntax, bool) {
    let Some(info) = slean_init::core_data::init::prelude::syntax_get_head_info_q(&stx)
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
    let leading = leading.clone().with_start_pos(start_pos);
    let info = SourceInfo::original(leading, p.clone(), trailing.clone(), end_pos.clone());
    (
        slean_init::core_data::init::meta::defs::syntax_set_head_info(stx, info),
        true,
    )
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
    let tokens = crate::parser::safe::entries2::get_token_table(pmctx.env().clone());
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
    crate::parser::safe::extension::with_cached_env(pmctx.env(), || {
        let mut p = mps.pos().clone();
        let mut recovering = mps.recovering();
        let mut messages = messages;
        let stx: Syntax;
        let tokens = crate::parser::safe::extension::get_token_table(pmctx.env());
        let ctx = run_context(c, pmctx, tokens);
        loop {
            if input_at_end(c, pos_usize(&p)) {
                stx = mk_eoi(c, &p);
                break;
            }
            let p0 = p.clone();
            // `andthenFn whitespace topLevelCommandParserFn`
            let s = b::whitespace(&ctx, initial_state(c, p.clone()));
            let s = if has_error(&s) {
                s
            } else {
                crate::parser::safe::extension::top_level_command_parser_fn(ctx.clone(), s)
            };
            for r in s.recovered_errors().iter() {
                let r: &Prod<PosRaw, Prod<SyntaxStack, Error>> = r;
                let m = mk_error_message(c, r.fst(), r.snd().fst(), r.snd().snd());
                messages = crate::data::vocab::message::add(m, messages);
            }
            p = s.pos().clone();
            if recovering
                && state_stack_size(&s) != 0
                && crate::data::vocab::syntax::is_antiquot(&stack_back(s.stx_stack()))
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
                        || slean_init::core_data::init::prelude::syntax_get_pos_q(
                            &stack_back(s.stx_stack()),
                            false,
                        )
                        .get()
                        .is_none();
                    if !(recovering && ignore) {
                        let m = mk_error_message(c, s.pos(), s.stx_stack(), error_msg);
                        messages = crate::data::vocab::message::add(m, messages);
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
<<<<<<< branch
    }
    // `if let some startPos := mps.leadingStartPos? then (stx, _) := setLeadingStart stx startPos`:
    // the header was empty, so the first token's leading whitespace is anchored at the start of the
    // region.
    let stx = match mps.leading_start_pos_q().get() {
        Some(start) => set_leading_start(stx, start.clone()).0,
        None => stx,
    };
    // `{ pos, recovering, leadingStartPos? := none }`
    (
        stx,
        ModuleParserState::mk(p, recovering, LOption::none()),
        messages,
    )
}

/// The kind name of a module node, for callers outside.
pub fn module_kind() -> Name {
    b::name(&["Lean", "Parser", "Module", "module"])
||||||| base
    }
    // An empty header leaves the first token's leading whitespace to the first command (v4.37:
    // anchored at `leadingStartPos?`; up to v4.36 at the start of the file, `hasLeading`).
    let stx = match lean_types::compat::module_parser_state_leading_start(mps) {
        Some(start) => set_leading_start(stx, start).0,
        None => stx,
    };
    (
        stx,
        lean_types::compat::module_parser_state_mk(p, recovering, None),
        messages,
    )
}

/// The kind name of a module node, for callers outside.
pub fn module_kind() -> Name {
    b::name(&["Lean", "Parser", "Module", "module"])
=======
        // An empty header leaves the first token's leading whitespace to the first command (v4.37:
        // anchored at `leadingStartPos?`; up to v4.36 at the start of the file, `hasLeading`).
        let stx = match lean_types::compat::module_parser_state_leading_start(mps) {
            Some(start) => set_leading_start(stx, start).0,
            None => stx,
        };
        (
            stx,
            lean_types::compat::module_parser_state_mk(p, recovering, None),
            messages,
        )
    })
>>>>>>> main
}

/// `mkError ref msg` of `parseHeader`: an error spanning `ref`.
fn header_error(
    c: &InputContext,
    r#ref: &Syntax,
    msg: &str,
) -> BaseMessage<lean_types::lean::message::MessageData> {
    let p = slean_init::core_data::init::prelude::syntax_get_pos_q(r#ref, false)
        .get()
        .cloned()
        .unwrap_or_else(|| pos(0));
    let end = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(r#ref, false)
        .get()
        .cloned()
        .unwrap_or_else(|| p.clone());
    let to_position =
        |p: &PosRaw| crate::data::data::position::to_position(c.file_map().clone(), p);
    BaseMessage::mk(
        c.file_name().clone(),
        to_position(&p),
        LOption::some(to_position(&end)),
        true,
        MessageSeverity::Error,
        false,
        LString::new(""),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(msg)),
    )
}

/// The node's arguments when `stx` is a node of kind `k` with `n` arguments (a quotation pattern).
fn node_args_of(stx: &Syntax, k: &[&str], n: usize) -> Option<Vec<Syntax>> {
    let args = b::node_args(stx);
    (args.len() == n && b::is_of_kind(stx, &b::name(k))).then(|| args.iter().cloned().collect())
}

/// The token of an optional `$[tk%$x]?` part: the null node's first argument, if any.
fn opt_tk(stx: &Syntax) -> Option<Syntax> {
    b::node_args(stx).get(0).cloned()
}

/// `parseHeader inputCtx startPos : IO (TSyntax ``Module.header × ModuleParserState × MessageLog)`
/// (src/Lean/Parser/Module.lean): the header from `startPos` (Lean's default `0`), parsed in an
/// empty environment with the header's tokens, its errors, and the import modifiers that need
/// `module`.
#[lean_obj::lean_export("Lean.Parser.parseHeader", io, boxed)]
pub fn parse_header(
    c: InputContext,
    start_pos: PosRaw,
) -> Result<
    Prod<Syntax, Prod<ModuleParserState, MessageLog>>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::ProdApi as _;
    let dummy_env = crate::env::environment::mk_empty_environment(0)?;
    let tokens = update_tokens(crate::parser::safe::entries2::get_token_table(
        dummy_env.clone(),
    ));
    let pmctx = ParserModuleContext::mk(
        dummy_env,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        Name::anonymous(),
        List::nil(),
    );
    let ctx = run_context(&c, &pmctx, tokens);
    // `andthenFn whitespace Module.header.fn`, from `{ mkParserState inputCtx.inputString with
    // pos := startPos }`
    let s = b::whitespace(&ctx, initial_state(&c, start_pos.clone()));
    let s = if has_error(&s) {
        s
    } else {
        let header = crate::lean_globals::lean::parser::module::syntax::HEADER.get();
        super::types::run(&b::pfn(header), &ctx, s)
    };
    let stx = if state_stack_size(&s) == 0 {
        Syntax::missing()
    } else {
        stack_back(s.stx_stack())
    };
    let mut messages = crate::lean_globals::lean::message::EMPTY.get().clone();
    // `s.allErrors`: the recovered errors, then the final one
    for r in s.recovered_errors().iter() {
        let r: &Prod<PosRaw, Prod<SyntaxStack, Error>> = r;
        messages = crate::data::vocab::message::add(
            mk_error_message(&c, r.fst(), r.snd().fst(), r.snd().snd()),
            messages,
        );
    }
    if let Some(e) = s.error_msg().get() {
        messages = crate::data::vocab::message::add(
            mk_error_message(&c, s.pos(), s.stx_stack(), e),
            messages,
        );
    }
    // `(Module.header| $[module%$moduleTk?]? $[prelude]? $importsStx*)`
    if let Some(h) = node_args_of(&stx, &["Lean", "Parser", "Module", "header"], 3) {
        let module_tk = opt_tk(&h[0]);
        for imp in b::node_args(&h[2]).iter() {
            // `(Module.import| $[public%$pubTk?]? $[meta%$metaTk?]? import $[all%$allTk?]? $mod)`: six
            // arguments, `identWithPartialTrailingDot` being the identifier and an optional suffix
            let Some(i) = node_args_of(imp, &["Lean", "Parser", "Module", "import"], 6) else {
                continue;
            };
            let (pub_tk, meta_tk, all_tk) = (opt_tk(&i[0]), opt_tk(&i[1]), opt_tk(&i[3]));
            let add = |messages: MessageLog, tk: &Syntax, msg: &str| {
                crate::data::vocab::message::add(header_error(&c, tk, msg), messages)
            };
            if module_tk.is_none() {
                if let Some(tk) = &pub_tk {
                    messages = add(messages, tk, "cannot use `public import` without `module`");
                }
                if let Some(tk) = &meta_tk {
                    messages = add(messages, tk, "cannot use `meta import` without `module`");
                }
                if let Some(tk) = &all_tk {
                    messages = add(messages, tk, "cannot use `import all` without `module`");
                }
            } else if let (Some(tk), Some(_)) = (&all_tk, &pub_tk) {
                let m = slean_init::core_data::init::data::to_string::name::name_to_string(
                    slean_init::core_data::init::prelude::syntax_get_id(&i[4]),
                    true,
                );
                let msg = format!(
                    "cannot use `all` with `public import`; consider using separate `public import {m}` and `import all {m}` directives in order to import public data into the public scope and private data into the private scope.",
                    m = m.as_str()
                );
                messages = add(messages, tk, &msg);
            }
        }
    }
    let (stx, is_leading_set) = set_leading_start(stx, start_pos.clone());
    // `{ pos := s.pos, recovering := s.hasError,
    //    leadingStartPos? := if isLeadingSet then none else some startPos }`
    let mps = ModuleParserState::mk(
        s.pos().clone(),
        has_error(&s),
        if is_leading_set {
            LOption::none()
        } else {
            LOption::some(start_pos)
        },
    );
    Ok(Prod::new(stx, Prod::new(mps, messages)))
}

/// `testParseModuleAux env inputCtx s msgs stxs` (src/Lean/Parser/Module.lean): the commands up to
/// and including the terminal one, under `{ env, options := {} }`; with unreported messages at
/// the end, each printed and `failed to parse file` thrown.
pub fn test_parse_module_aux(
    env: lean_types::lean::environment::LeanEnvironment,
    c: InputContext,
    s: ModuleParserState,
    msgs: MessageLog,
    stxs: lean_obj::LArray<Syntax>,
) -> Result<lean_obj::LArray<Syntax>, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::init::system::io_error::{Error as IoError, ErrorApi as _};
    use lean_types::lean::message::MessageLogApi as _;
    let pmctx = ParserModuleContext::mk(
        env,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        Name::anonymous(),
        List::nil(),
    );
    let (mut state, mut msgs, mut stxs) = (s, msgs, stxs);
    loop {
        let (stx, st2, m2) = parse_command(&c, &pmctx, &state, msgs);
        let terminal = is_terminal_command(&stx);
        stxs = stxs.push(stx);
        if terminal {
            use slean_rt::containers::persistent_array::PersistentArrayExt;
            let unreported = m2.unreported().clone();
            if PersistentArrayExt::size(&unreported) == 0 {
                return Ok(stxs);
            }
            // `msgs.forM fun msg => msg.toString >>= IO.println`
            let to_string =
                lean_obj::closure::Closure::from_fn_with(vec![], 1, |_, mut a| a.remove(0));
            let inst = lean_types::init::data::to_string::basic::ToString::<LString>::from_obj(
                to_string.into_obj(),
            );
            let mut err = None;
            unreported.foldl((), |(), m| {
                if err.is_none() {
                    let s = crate::data::vocab::message_format::message_to_string_full(
                        m.clone(),
                        false,
                    );
                    if let Err(e) = slean_init::system::init::system::io::println(
                        ::lean_obj::retype(inst.clone()),
                        ::lean_obj::retype(s),
                    ) {
                        err = Some(e);
                    }
                }
            });
            if let Some(e) = err {
                return Err(e);
            }
            return Err(IoError::user_error(LString::new("failed to parse file")));
        }
        state = st2;
        msgs = m2;
    }
}

/// `testParseModule env fname contents`: the header and every command of `contents`, as a
/// `Lean.Parser.Module.module` node.
#[lean_obj::lean_export("Lean.Parser.testParseModule", io, boxed)]
pub fn test_parse_module(
    env: lean_types::lean::environment::LeanEnvironment,
    fname: LString,
    contents: LString,
) -> Result<Syntax, lean_types::init::system::io_error::Error> {
    use lean_types::ProdApi as _;
    // `mkInputContext contents fname` (normalizeLineEndings := true, endPos := contents.rawEndPos)
    let end_pos = pos(contents.as_str().len());
    let c = super::extension::mk_input_context(&contents, &fname, true, &end_pos);
    let r = parse_header(c.clone(), PosRaw::mk(lean_obj::Nat::small(0)))?;
    let (header, rest) = (r.fst().clone(), r.snd().clone());
    let (state, messages) = (rest.fst().clone(), rest.snd().clone());
    let cmds = test_parse_module_aux(env, c, state, messages, lean_obj::LArray::new())?;
    let none = lean_types::init::prelude::SourceInfo::none();
    let list = Syntax::node(none.clone(), b::name(&["null"]), cmds);
    let module = b::name(&["Lean", "Parser", "Module", "module"]);
    Ok(Syntax::node(
        none,
        module,
        lean_obj::LArray::from_vec(vec![header, list]),
    ))
}

/// `testParseFile env fname`: `testParseModule env fname.toString (← IO.FS.readFile fname)`.
#[lean_obj::lean_export("Lean.Parser.testParseFile", io, boxed)]
pub fn test_parse_file(
    env: lean_types::lean::environment::LeanEnvironment,
    fname: lean_types::init::system::file_path::FilePath,
) -> Result<Syntax, lean_types::init::system::io_error::Error> {
    use lean_types::init::system::file_path::FilePathApi as _;
    let contents = slean_init::system::init::system::io::read_file(&fname)?;
    test_parse_module(env, fname.to_string().clone(), contents)
}
