//! Port of Lean v4.36.0's `src/Lean/DocString/Add.lean` (Copyright Lean FRO, LLC; Apache 2.0) on
//! the safe API: parsing Verso docstrings from their source or text, elaborating them for their
//! declaration or module, and adding docstrings to the environment.
//!
//! The monad-generic helpers (`validateDocComment`, `addMarkdownDocString`,
//! `addVersoDocStringCore`, `addVersoModDocStringCore`) stay compiled: the ports call their
//! `TermElabM` specializations.

use crate::doc::elab::doc_string as ds;
use crate::doc::elab::doc_string::names;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    Except, ExceptApi, PosRaw, PosRawApi, Syntax, SyntaxView, TSyntax, TSyntaxApi,
};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::doc_string::add::{VersoDocResult, VersoDocResultApi};
slean_version::if_ge_4_36! {
    use lean_types::lean::doc_string::add::{
        VersoDocstringMarkup, VersoDocstringMarkupApi, VersoDocstringMarkupView,
        VersoDocstringView, VersoDocstringViewApi,
    };
}
use crate::core::rt::message as msg;
use crate::m;
use lean_types::lean::doc_string::deferred_check::DeferredCheck;
use lean_types::lean::doc_string::extension::{Snippet, VersoDocString, VersoDocStringApi};
use lean_types::lean::doc_string::parser::{BlockCtxt, BlockCtxtApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageData, MessageSeverity};
use lean_types::lean::parser::types::{
    InputContext, InputContextApi, ParserModuleContext, ParserModuleContextApi, ParserStateApi,
};
use lean_types::monad::{CoreM, TermM};
use lean_types::{Option as LOption, OptionApi, Prod, ProdApi};

type R<T> = Result<T, Exception>;
/// `Message`.
type Message = BaseMessage<MessageData>;
/// The three positions a Verso docstring is read from.
type Range3 = Prod<PosRaw, Prod<PosRaw, PosRaw>>;

fn ls(s: &str) -> LString {
    LString::new(s)
}

/// `String.Pos.Raw.byteIdx`.
fn byte_idx(p: &PosRaw) -> &Nat {
    p.byte_idx()
}

/// `s.rawEndPos`.
fn raw_end_pos(s: &LString) -> PosRaw {
    PosRaw::mk(Nat::small(s.as_str().len()))
}

/// `stx.getPos? (canonicalOnly := true)`.
fn canonical_pos(stx: &Syntax) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_pos_q(stx, true)
        .get()
        .cloned()
}

/// `mkVersoParseMessage ictx pos e`: the parse error as a message, its range located by the
/// docstring parser.
pub fn mk_verso_parse_message(
    ictx: InputContext,
    pos: PosRaw,
    e: lean_types::lean::parser::types::Error,
) -> Message {
    let r = crate::parser::safe::doc::locate_error(&ictx, pos, e);
    let (pos, rest) = (r.fst().clone(), r.snd().clone());
    let (end_pos_q, e) = (rest.fst().clone(), rest.snd().clone());
    let file_map = ictx.file_map().clone();
    let p = crate::data::data::position::to_position(file_map.clone(), &pos);
    let end_pos = LOption::from_option(
        end_pos_q
            .get()
            .map(|ep| crate::data::data::position::to_position(file_map, ep)),
    );
    let data = msg::of_text_string(crate::parser::safe::entries::error_to_string(e));
    Message::mk(
        ictx.file_name().clone(),
        p,
        end_pos,
        true,
        MessageSeverity::Error,
        false,
        ls(""),
        data,
    )
}

slean_version::if_ge_4_36! {
/// `VersoDocstringMarkup.stx m`: the syntax that covers the markup.
pub fn verso_docstring_markup_stx(m: &VersoDocstringMarkup) -> Syntax {
    match m.view() {
        VersoDocstringMarkupView::Document { doc } => doc.raw().clone(),
        VersoDocstringMarkupView::ParseFailure { text } => text.clone(),
        VersoDocstringMarkupView::_Phantom(..) => unreachable!(),
    }
}

/// `VersoDocstringView.of docComment`: the comment's delimiters and markup.
pub fn verso_docstring_view_of(doc_comment: &TSyntax) -> VersoDocstringView {
    let body = ds::arg(doc_comment.raw(), 1);
    let first = ds::arg(&body, 0);
    let markup = if lean_calls::init::prelude::is_of_kind(
        first.clone(),
        crate::lean_globals::lean::doc_string::syntax::PARSE_FAILURE_KIND.get(),
    ) {
        VersoDocstringMarkup::parse_failure(ds::arg(&first, 0))
    } else {
        VersoDocstringMarkup::document(TSyntax::mk(first))
    };
    VersoDocstringView::mk(ds::arg(doc_comment.raw(), 0), markup, ds::arg(&body, 1))
}
}

/// `noSourceLocation what`: the report for a part of a comment without a source position.
pub fn no_source_location(what: LString) -> MessageData {
    m!(
        "The ",
        ds::str_msg(what),
        " of this documentation comment has no source location, so it cannot be parsed."
    )
}

fn range3(a: PosRaw, b: PosRaw, c: PosRaw) -> Range3 {
    Prod::new(a, Prod::new(b, c))
}

slean_version::if_ge_4_36! {
/// `docCommentRange view`: the opening delimiter's, the markup's and the closing delimiter's
/// canonical positions.
pub fn doc_comment_range(view: &VersoDocstringView) -> Except<MessageData, Range3> {
    let Some(open_pos) = canonical_pos(view.opener()) else {
        return Except::error(no_source_location(ls("opening delimiter")));
    };
    let Some(start_pos) = canonical_pos(&verso_docstring_markup_stx(view.markup())) else {
        return Except::error(no_source_location(ls("content")));
    };
    let Some(end_pos) = canonical_pos(view.closer()) else {
        return Except::error(no_source_location(ls("closing delimiter")));
    };
    Except::ok(range3(open_pos, start_pos, end_pos))
}
}

/// `docStringRange docComment`: the canonical positions of a comment's opening delimiter, content
/// and closing delimiter.
pub fn doc_string_range(doc_comment: &TSyntax) -> Except<MessageData, Range3> {
    let parts = match doc_comment.raw().view() {
        SyntaxView::Node { args, .. } if args.len() == 2 => match args.get(1).map(|a| a.view()) {
            Some(SyntaxView::Node { args: inner, .. }) if inner.len() == 2 => Some((
                args.get(0).unwrap().clone(),
                inner.get(0).unwrap().clone(),
                inner.get(1).unwrap().clone(),
            )),
            _ => None,
        },
        _ => None,
    };
    let Some((opener, content, closer)) = parts else {
        return Except::error(ds::str_msg(ls(
            "This documentation comment has an unexpected structure, so it cannot be parsed.",
        )));
    };
    let Some(open_pos) = canonical_pos(&opener) else {
        return Except::error(no_source_location(ls("opening delimiter")));
    };
    let Some(start_pos) = canonical_pos(&content) else {
        return Except::error(no_source_location(ls("content")));
    };
    let Some(end_pos) = canonical_pos(&closer) else {
        return Except::error(no_source_location(ls("closing delimiter")));
    };
    Except::ok(range3(open_pos, start_pos, end_pos))
}

/// The Core context's `getOptions`, `getCurrNamespace` and `getOpenDecls` as a parser module
/// context over `env`.
fn parser_module_context(
    core: &CoreM<'_>,
    env: lean_types::lean::environment::LeanEnvironment,
) -> ParserModuleContext {
    let ctx = core.ctx();
    ParserModuleContext::mk(
        env,
        crate::core::rt::compat::core_ctx_checked_options(ctx),
        ctx.to_cold().curr_namespace().clone(),
        ctx.to_cold().open_decls().clone(),
    )
}

/// `Doc.Parser.documentFn blockContext` as a `ParserFn` value.
fn document_fn(block_context: BlockCtxt) -> Obj {
    Closure::from_fn_with(vec![block_context.into_obj()], 2, |caps, args| {
        let mut args = args.into_iter();
        let c = Value::from_obj(args.next().unwrap());
        let s = Value::from_obj(args.next().unwrap());
        slean_version::if_else_ge_4_36!({
            crate::parser::safe::doc_entries::document_fn(BlockCtxt::from_obj(caps[0].clone()), c, s)
        } else {
            {
                use lean_types::lean::parser::types::{ParserContext, ParserState};
                lean_obj::import! {
                    fn doc_v435(bc: BlockCtxt, c: ParserContext, s: ParserState) -> ParserState =
                        "l_Lean_Doc_Parser_document";
                }
                doc_v435(BlockCtxt::from_obj(caps[0].clone()), c, s)
            }
        })
        .into_obj()
    })
    .into_obj()
}

/// `logMessage msg` at `CoreM` (its `MonadLog` instance).
fn core_log_message(core: &mut CoreM<'_>, message: Message) -> R<()> {
    use lean_types::lean::log::MonadLogApi;
    let inst = crate::lean_globals::lean::core_m::INST_MONAD_LOG_CORE_M.get();
    Closure::from_obj(inst.log_message().clone())
        .call(core, vec![message.into_obj()])
        .map(drop)
        .map_err(Exception::from_obj)
}

/// `parseVersoDocStringAt openPos startPos endPos`: the Verso docstring of the current file whose
/// comment opens at `openPos` and whose content spans `startPos` to `endPos`, parsed; each parse
/// error is logged when it does not parse.
pub fn parse_verso_doc_string_at(
    core: &mut CoreM<'_>,
    open_pos: &PosRaw,
    start_pos: PosRaw,
    end_pos: PosRaw,
) -> R<LOption<TSyntax>> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::data::position::FileMapApi;
    let text = core.ctx().to_cold().file_map().clone();
    let source_end = raw_end_pos(text.source());
    let end_pos = if byte_idx(&end_pos) <= byte_idx(&source_end) {
        end_pos
    } else {
        source_end
    };
    let env = core.env();
    let file_name = core.ctx().to_cold().file_name().clone();
    let ictx = InputContext::mk(
        text.source().clone(),
        file_name,
        text.clone(),
        end_pos.clone(),
    );
    let pmctx = parser_module_context(core, env.clone());
    let block_ctxt = slean_version::if_else_ge_4_36!({
        crate::parser::safe::doc_entries::block_ctxt_for_doc_string(
            text.clone(),
            open_pos,
            start_pos.clone(),
            end_pos,
        )
    } else {
        {
            let _ = open_pos;
            lean_obj::import! {
                fn for_doc_v435(
                    text: Obj,
                    start_pos: PosRaw,
                    end_pos: PosRaw,
                ) -> BlockCtxt = "l_Lean_Doc_Parser_BlockCtxt_forDocString";
            }
            for_doc_v435(text.clone().into_obj(), start_pos.clone(), end_pos)
        }
    });
    let s = crate::parser::safe::entries::parser_state_set_pos(
        crate::parser::safe::entries2::mk_parser_state(text.source()),
        start_pos,
    );
    let s = crate::parser::safe::entries::parser_fn_run(
        document_fn(block_ctxt),
        ictx.clone(),
        pmctx,
        crate::parser::safe::entries2::get_token_table(env),
        s,
    );
    let errors = crate::parser::safe::entries::parser_state_all_errors(s.clone());
    if errors.is_empty() {
        return Ok(LOption::some(TSyntax::mk(
            crate::parser::safe::entries::syntax_stack_back(s.stx_stack()),
        )));
    }
    for e in errors.iter() {
        let (pos, err) = (e.fst().clone(), e.snd().snd().clone());
        core_log_message(core, mk_verso_parse_message(ictx.clone(), pos, err))?;
    }
    Ok(LOption::none())
}

/// `parseVersoDocString docComment`: the docstring parsed as Verso from its source range.
pub fn parse_verso_doc_string(core: &mut CoreM<'_>, doc_comment: &TSyntax) -> R<LOption<TSyntax>> {
    use lean_types::init::prelude::ExceptView;
    let range = match doc_string_range(doc_comment).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => {
            return crate::doc::log::throw_error(core, a0.clone());
        }
        ExceptView::_Phantom(..) => unreachable!(),
    };
    let (open_pos, rest) = (range.fst().clone(), range.snd().clone());
    parse_verso_doc_string_at(core, &open_pos, rest.fst().clone(), rest.snd().clone())
}

slean_version::if_ge_4_36! {
/// `reportVersoParseFailure view`: the parse errors of a docstring the parser recorded as a
/// failure, logged at their positions.
pub fn report_verso_parse_failure(core: &mut CoreM<'_>, view: &VersoDocstringView) -> R<()> {
    use lean_types::init::prelude::ExceptView;
    let range = match doc_comment_range(view).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => {
            return crate::doc::log::throw_error(core, a0.clone());
        }
        ExceptView::_Phantom(..) => unreachable!(),
    };
    let (open_pos, rest) = (range.fst().clone(), range.snd().clone());
    parse_verso_doc_string_at(core, &open_pos, rest.fst().clone(), rest.snd().clone()).map(drop)
}
}

/// The `VersoDocResult` of no content.
fn empty_result() -> VersoDocResult {
    VersoDocResult::mk(
        VersoDocString::mk(LArray::new(), LArray::new()),
        LArray::new(),
    )
}

/// `execVersoBlocks declName binders blocks fileMap?`: the blocks elaborated for the declaration in
/// batch mode with info trees off, their messages logged at the current reference.
pub fn exec_verso_blocks(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    binders: &Syntax,
    blocks: Obj,
    file_map_q: LOption<lean_types::lean::data::position::FileMap>,
) -> R<VersoDocResult> {
    use lean_types::lean::elab::doc_string::SuggestionMode;
    use lean_types::lean::message::BaseMessageApi as _;
    let msgs = crate::env::core_m_ops::get_and_empty_message_log(t.inner_mut().inner_mut())?;
    let r = (|| -> R<_> {
        let run = |t: &mut TermM<'_>| {
            ds::doc_m_exec(t, decl_name.clone(), binders, SuggestionMode::Batch, |m| {
                ds::elab_blocks(m, blocks.clone())
            })
        };
        let val =
            crate::elab::info_tree::main::with_enable_info_tree(t, false, |t| {
                match file_map_q.get() {
                    Some(file_map) => {
                        let ctx = t.inner().inner().ctx().clone();
                        let cold = ctx.to_cold().clone().with_file_map(file_map.clone());
                        let ctx = ctx.with_to_cold(cold);
                        t.with_inner(
                            |meta| meta.map_inner(|core| core.reborrow_with_ctx(&ctx)),
                            |t| run(t),
                        )
                    }
                    None => run(t),
                }
            })?;
        let msgs2 = crate::env::core_m_ops::get_and_empty_message_log(t.inner_mut().inner_mut())?;
        Ok((val, msgs2))
    })();
    crate::env::core_m_ops::set_message_log(t.inner_mut().inner_mut(), msgs)?;
    let (val, msgs2) = r?;
    for message in crate::data::vocab::message::to_array(&msgs2).iter() {
        let r = t.inner().inner().ctx().r#ref().clone();
        crate::doc::log::log_at(
            t,
            &r,
            message.data().clone(),
            message.severity(),
            message.is_silent(),
        )?;
    }
    let (text_subs, deferred) = (val.fst().clone(), val.snd().clone());
    Ok(VersoDocResult::mk(
        VersoDocString::mk(text_subs.fst().clone(), text_subs.snd().clone()),
        deferred,
    ))
}

/// `execVersoBlocks`'s entry.
pub fn exec_verso_blocks_entry(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    binders: Syntax,
    blocks: Obj,
    file_map_q: LOption<lean_types::lean::data::position::FileMap>,
) -> R<VersoDocResult> {
    exec_verso_blocks(t, decl_name, &binders, blocks, file_map_q)
}

/// `versoDocStringOfText declName binders docComment`: the text parsed as a Verso document and
/// elaborated for the declaration, its messages at the current reference.
pub fn verso_doc_string_of_text(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    binders: Syntax,
    doc_comment: LString,
) -> R<VersoDocResult> {
    use crate::core::rt::CoreOps;
    let env = t.inner().inner().env();
    let file_name = t.inner().inner().ctx().to_cold().file_name().clone();
    let file_map = crate::data::data::position::of_string(doc_comment.clone());
    let ictx = InputContext::mk(
        doc_comment.clone(),
        file_name,
        file_map.clone(),
        raw_end_pos(&doc_comment),
    );
    let pmctx = parser_module_context(t.inner().inner(), env.clone());
    let s = crate::parser::safe::entries2::mk_parser_state(&doc_comment);
    let s = crate::parser::safe::entries::parser_fn_run(
        default_document_fn(),
        ictx,
        pmctx,
        crate::parser::safe::entries2::get_token_table(env),
        s,
    );
    let errors = crate::parser::safe::entries::parser_state_all_errors(s.clone());
    if !errors.is_empty() {
        for e in errors.iter() {
            let err = e.snd().snd().clone();
            let text = crate::parser::safe::entries::error_to_string(err);
            crate::doc::log::log_error(t, msg::of_text_string(text))?;
        }
        return Ok(empty_result());
    }
    let doc = TSyntax::mk(crate::parser::safe::entries::syntax_stack_back(
        s.stx_stack(),
    ));
    let blocks = slean_version::if_else_ge_4_36!({
        lean_obj::Value::into_obj(crate::parser::safe::doc_constants::get_verso_blocks(&doc))
    } else {
        lean_calls::init::prelude::get_args(doc.raw()).into_obj()
    });
    exec_verso_blocks(t, decl_name, &binders, blocks, LOption::some(file_map))
}

/// `Doc.Parser.documentFn` with the default block context `{}`.
fn default_document_fn() -> Obj {
    use lean_types::lean::data::position::{Position, PositionApi};
    let bc = slean_version::if_else_ge_4_36!({
        BlockCtxt::mk(
            true,
            false,
            LOption::none(),
            Position::mk(Nat::small(1), Nat::small(0)),
            Nat::small(0),
        )
    } else {
        {
            use lean_types::{List, ListApi as _};
            BlockCtxt::mk(
                Nat::small(0),
                LOption::none(),
                List::nil(),
                Position::mk(Nat::small(1), Nat::small(0)),
                Nat::small(0),
            )
        }
    });
    document_fn(bc)
}

/// `versoDocString declName binders docComment`: the docstring elaborated as Verso, re-parsed from
/// its source when it has positions and from its text otherwise.
pub fn verso_doc_string(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    binders: Syntax,
    doc_comment: &TSyntax,
) -> R<VersoDocResult> {
    use lean_types::lean::elab::doc_string::SuggestionMode;
    names! {
        VERSO_COMMENT_BODY = "Lean.Parser.Command.versoCommentBody";
    }
    let body = ds::arg(doc_comment.raw(), 1);
    let has_range = matches!(
        doc_string_range(doc_comment).view(),
        lean_types::init::prelude::ExceptView::Ok { .. }
    );
    if has_range {
        let Some(stx) = parse_verso_doc_string(t.inner_mut().inner_mut(), doc_comment)?
            .get()
            .cloned()
        else {
            return Ok(empty_result());
        };
        let blocks = slean_version::if_else_ge_4_36!({
            lean_obj::Value::into_obj(crate::parser::safe::doc_constants::get_verso_blocks(&stx))
        } else {
            lean_calls::init::prelude::get_args(stx.raw()).into_obj()
        });
        let r = ds::doc_m_exec(t, decl_name, &binders, SuggestionMode::Interactive, |m| {
            ds::elab_blocks(m, blocks)
        })?;
        let (text_subs, deferred) = (r.fst().clone(), r.snd().clone());
        return Ok(VersoDocResult::mk(
            VersoDocString::mk(text_subs.fst().clone(), text_subs.snd().clone()),
            deferred,
        ));
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(body, VERSO_COMMENT_BODY.get()) {
        return slean_version::if_else_ge_4_36!({
            {
                let view = verso_docstring_view_of(doc_comment);
                match view.markup().view() {
                    VersoDocstringMarkupView::ParseFailure { text } => {
                        let text = crate::data::vocab::syntax::get_atom_val(text);
                        verso_doc_string_of_text(t, decl_name, binders, text)
                    }
                    VersoDocstringMarkupView::Document { doc } => {
                        let blocks = ::lean_obj::retype(crate::parser::safe::doc_constants::get_verso_blocks(doc));
                        exec_verso_blocks(t, decl_name, &binders, blocks, LOption::none())
                    }
                    VersoDocstringMarkupView::_Phantom(..) => unreachable!(),
                }
            }
        } else {
            {
                let blocks = lean_calls::init::prelude::get_args(&ds::arg(doc_comment.raw(), 1));
                exec_verso_blocks(t, decl_name, &binders, blocks.into_obj(), LOption::none())
            }
        });
    }
    let text = slean_init::core_data::init::meta::defs::tsyntax_get_doc_string(doc_comment);
    verso_doc_string_of_text(t, decl_name, binders, text)
}

/// `versoModDocString range doc`: a module docstring elaborated as a snippet nested after the
/// module's last one.
pub fn verso_mod_doc_string(
    t: &mut TermM<'_>,
    range: lean_types::lean::data::declaration_range::DeclarationRange,
    doc: &TSyntax,
) -> R<Prod<Snippet, LArray<DeferredCheck>>> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::elab::doc_string::SuggestionMode;
    let env = t.inner().inner().env();
    let docs = crate::parser::safe::doc_extension::rest::get_main_verso_module_docs(env);
    let level = crate::parser::safe::doc_extension::entries::terminal_nesting(&docs)
        .get()
        .map(ds::nat_succ);
    let level = level.unwrap_or_else(|| Nat::small(0));
    let blocks = slean_version::if_else_ge_4_36!({
        lean_obj::Value::into_obj(crate::parser::safe::doc_constants::get_verso_blocks(doc))
    } else {
        lean_calls::init::prelude::get_args(doc.raw()).into_obj()
    });
    ds::doc_m_exec_for_module(t, SuggestionMode::Interactive, |m| {
        ds::elab_mod_snippet(m, range, &blocks, level)
    })
}

/// `versoDocStringFromString declName docComment`: the text elaborated as the declaration's Verso
/// docstring, with no binders.
pub fn verso_doc_string_from_string(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    doc_comment: LString,
) -> R<VersoDocResult> {
    let binders = slean_init::core_data::init::prelude::mk_null_node(LArray::new());
    verso_doc_string_of_text(t, decl_name, binders, doc_comment)
}

/// `throw` unless the declaration is in the current module (`invalid doc string, declaration
/// '{declName}' is in an imported module`).
fn check_not_imported(t: &mut TermM<'_>, decl_name: &lean_types::init::prelude::Name) -> R<()> {
    use crate::core::rt::CoreOps;
    let env = t.inner().inner().env();
    if crate::env::environment::get_module_idx_for_q(&env, decl_name)
        .get()
        .is_some()
    {
        let s = format!(
            "invalid doc string, declaration '{}' is in an imported module",
            ds::name_to_string(decl_name).as_str()
        );
        return crate::doc::log::throw_error(t, msg::of_text_string(ls(&s)));
    }
    Ok(())
}

/// `addVersoDocString declName binders docComment`.
pub fn add_verso_doc_string(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    binders: Syntax,
    doc_comment: &TSyntax,
) -> R<()> {
    // spec 036 FR2: Lean <= v4.35 parses Verso docstrings into `Lean.Doc.Syntax.*` instead of
    // v4.36's `Lean.Doc.Parser.*` + `Lean.DocString.View`, and `slean-doc` exports 0 modules on
    // <= v4.35; delegate direct Rust calls (e.g. `slean-elab-decl`) to the version's compiled
    // `Lean.addVersoDocString`.
    slean_version::if_else_ge_4_36!({
        {
            check_not_imported(t, &decl_name)?;
            let r = verso_doc_string(t, decl_name.clone(), binders, doc_comment)?;
            add_verso_doc_string_core_term(
                t,
                decl_name,
                r.to_verso_doc_string().clone(),
                r.deferred_checks().clone(),
            )
        }
    } else {
        {
            lean_obj::import! {
                #[slot]
                fn add_verso_v435(
                    m: &mut TermM<'_>,
                    decl_name: lean_types::init::prelude::Name,
                    binders: Syntax,
                    doc_comment: TSyntax,
                ) -> Result<Obj, Exception> = "l_Lean_addVersoDocString"(decl_name, binders, doc_comment, m..6);
            }
            add_verso_v435(t, decl_name, binders, doc_comment.clone()).map(|_| ())
        }
    })
}

/// `addVersoDocStringFromString declName docComment`.
pub fn add_verso_doc_string_from_string(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    doc_comment: LString,
) -> R<()> {
    slean_version::if_else_ge_4_36!({
        {
            check_not_imported(t, &decl_name)?;
            let r = verso_doc_string_from_string(t, decl_name.clone(), doc_comment)?;
            add_verso_doc_string_core_term(
                t,
                decl_name,
                r.to_verso_doc_string().clone(),
                r.deferred_checks().clone(),
            )
        }
    } else {
        {
            lean_obj::import! {
                #[slot]
                fn add_verso_from_str_v435(
                    m: &mut TermM<'_>,
                    decl_name: lean_types::init::prelude::Name,
                    doc_comment: LString,
                ) -> Result<Obj, Exception> = "l_Lean_addVersoDocStringFromString"(decl_name, doc_comment, m..6);
            }
            add_verso_from_str_v435(t, decl_name, doc_comment).map(|_| ())
        }
    })
}

/// `addDocStringOf isVerso declName binders docComment`.
pub fn add_doc_string_of(
    t: &mut TermM<'_>,
    is_verso: bool,
    decl_name: lean_types::init::prelude::Name,
    binders: Syntax,
    doc_comment: TSyntax,
) -> R<()> {
    if is_verso {
        add_verso_doc_string(t, decl_name, binders, &doc_comment)
    } else {
        add_markdown_doc_string_term(t, decl_name, &doc_comment)
    }
}

/// `addDocString declName binders docComment`: Verso or Markdown by the comment's syntax.
pub fn add_doc_string(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    binders: Syntax,
    doc_comment: TSyntax,
) -> R<()> {
    let is_verso = crate::parser::safe::doc_extension::is_verso_doc_comment(doc_comment.raw());
    add_doc_string_of(t, is_verso, decl_name, binders, doc_comment)
}

/// `addDocString' declName binders docString?`.
pub fn add_doc_string_prime(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    binders: Syntax,
    doc_string_q: LOption<TSyntax>,
) -> R<()> {
    match doc_string_q.get() {
        Some(d) => add_doc_string(t, decl_name, binders, d.clone()),
        None => Ok(()),
    }
}

/// `addVersoModDocString range doc`.
pub fn add_verso_mod_doc_string(
    t: &mut TermM<'_>,
    range: lean_types::lean::data::declaration_range::DeclarationRange,
    doc: &TSyntax,
) -> R<()> {
    slean_version::if_else_ge_4_36!({
        {
            let r = verso_mod_doc_string(t, range, doc)?;
            add_verso_mod_doc_string_core_term(t, r.fst().clone(), r.snd().clone())
        }
    } else {
        {
            lean_obj::import! {
                #[slot]
                fn add_verso_mod_v435(
                    m: &mut TermM<'_>,
                    range: lean_types::lean::data::declaration_range::DeclarationRange,
                    doc: &TSyntax,
                ) -> Result<Obj, Exception> = "l_Lean_addVersoModDocString"(range, doc, m..6);
            }
            add_verso_mod_v435(t, range, doc).map(|_| ())
        }
    })
}

/// An `IO` result lifted into `TermElabM`: an error becomes an error at the current reference.
fn lift_io<T>(t: &mut TermM<'_>, r: Result<T, lean_types::init::system::io_error::Error>) -> R<T> {
    use lean_types::lean::exception::ExceptionApi;
    match r {
        Ok(v) => Ok(v),
        Err(e) => {
            let r = t.inner().inner().ctx().r#ref().clone();
            let s = slean_init::system::init::system::io_error::to_string(e);
            Err(Exception::error(r, msg::of_text_string(s)))
        }
    }
}

/// `makeDocStringVerso declName`: the declaration's Markdown docstring (its own or builtin)
/// replaced by its elaboration as Verso.
pub fn make_doc_string_verso(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::init::core::SumView;
    let env = t.inner().inner().env();
    let doc = crate::parser::safe::doc_extension::rest::find_internal_doc_string_q(
        env,
        decl_name.clone(),
        true,
    );
    let doc = lift_io(t, doc)?;
    let Some(doc) = doc.get().cloned() else {
        let msg = m!(
            "No documentation found for `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "`"
        );
        return crate::doc::log::throw_error(t, msg);
    };
    let md = match doc.view() {
        SumView::Inl { val } => val.clone(),
        _ => {
            let msg = m!(
                "Documentation for `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` is already in Verso format"
            );
            return crate::doc::log::throw_error(t, msg);
        }
    };
    let removed = crate::parser::safe::doc_extension::rest::remove_builtin_doc_string(&decl_name);
    lift_io(t, removed)?;
    remove_doc_string_core_term(t, decl_name.clone())?;
    add_verso_doc_string_from_string(t, decl_name, md)
}

// ---------------------------------------------------------------------------------------------
// The module's monad-generic functions in their Rust callers' monad, `TermElabM`:
// `validateDocComment`, `addMarkdownDocString` (with Extension's `getDocStringText`),
// `addVersoDocStringCore` and `addVersoModDocStringCore`.

/// `withRef ref x` in `TermElabM`.
pub(crate) fn term_with_ref<T>(
    t: &mut TermM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    let core_ctx = t.inner().inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    t.with_inner(|meta| meta.map_inner(|core| core.rebind(&core_ctx)), f)
}

/// `throwError msg` in `TermElabM`.
fn term_throw_error<T>(t: &mut TermM<'_>, msg: MessageData) -> R<T> {
    crate::doc::log::throw_error(t, msg)
}

/// `throwErrorAt ref msg` in `TermElabM`.
fn term_throw_error_at<T>(t: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> R<T> {
    term_with_ref(t, r, |t| term_throw_error(t, msg))
}

/// `modifyEnv f` in `TermElabM` (MetaM's: the Core and Meta caches reset).
fn term_modify_env(
    t: &mut TermM<'_>,
    f: impl FnOnce(
        lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::environment::LeanEnvironment,
) {
    crate::meta::imports::meta_modify_env(t.inner_mut(), f);
}

static COMMENT_BODY: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::{Name, NameApi as _};
        ["Lean", "Parser", "Command", "commentBody"]
            .iter()
            .fold(Name::anonymous(), |p, s| Name::str(p, ls(s)))
    });

/// `getDocStringText stx` in `TermElabM` (Lean.DocString.Extension): the comment body's text.
pub fn get_doc_string_text_term(t: &mut TermM<'_>, stx: &TSyntax) -> R<LString> {
    if let Some(text) = crate::parser::safe::doc_extension::extract_doc_string_text(stx.raw()) {
        return Ok(text);
    }
    use lean_types::lean::message::MessageDataApi as _;
    let msg = MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(ls(
            "unexpected doc string",
        )),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            stx.raw().clone(),
        )),
    );
    term_throw_error_at(t, stx.raw(), msg)
}

/// `validateDocComment docstring` in `TermElabM`: each invalid manual link logged, at its own
/// position when the comment has one.
pub fn validate_doc_comment_term(t: &mut TermM<'_>, docstring: &TSyntax) -> R<()> {
    let str = slean_init::core_data::init::meta::defs::tsyntax_get_doc_string(docstring);
    let body =
        slean_init::core_data::init::prelude::syntax_get_arg(docstring.raw(), &Nat::small(1));
    let pos_q: Option<PosRaw> = slean_init::core_data::init::prelude::syntax_get_head_info_q(&body)
        .get()
        .and_then(|info| {
            slean_init::core_data::init::prelude::source_info_get_pos_q(info, false)
                .get()
                .cloned()
        });
    let r = Prod::<LArray<Prod<Prod<PosRaw, PosRaw>, LString>>, LString>::from_obj(
        crate::parser::safe::links::entries::rewrite_manual_links_core(str.clone()),
    );
    for e in r.fst().iter() {
        let (range, err) = (e.fst(), e.snd());
        let (start, stop) = (range.fst(), range.snd());
        let msg = msg::of_text_string(err.clone());
        match &pos_q {
            Some(pos) => {
                use lean_types::init::prelude::{SourceInfoApi as _, SyntaxApi as _};
                let info = lean_types::init::prelude::SourceInfo::synthetic(
                    PosRaw::mk(pos.byte_idx().add(start.byte_idx())),
                    PosRaw::mk(pos.byte_idx().add(stop.byte_idx())),
                    false,
                );
                let text =
                    slean_rt_std::string::utf8_extract(&str, start.byte_idx(), stop.byte_idx());
                let url_stx = Syntax::atom(info, text);
                crate::doc::log::log_at(
                    t,
                    &url_stx,
                    msg,
                    lean_types::lean::message::MessageSeverity::Error,
                    false,
                )?;
            }
            None => {
                crate::doc::log::log_error(t, msg)?;
            }
        }
    }
    Ok(())
}

/// `addMarkdownDocString declName docComment` in `TermElabM`: the comment's text recorded after its
/// manual links are validated.
pub fn add_markdown_doc_string_term(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    doc_comment: &TSyntax,
) -> R<()> {
    use crate::core::rt::CoreOps;
    if matches!(
        decl_name.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) {
        return Ok(());
    }
    let env = t.inner().inner().env();
    if crate::env::environment::get_module_idx_for_q(&env, &decl_name)
        .get()
        .is_some()
    {
        let msg = m!(
            "invalid doc string, declaration `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "` is in an imported module"
        );
        return term_throw_error(t, msg);
    }
    validate_doc_comment_term(t, doc_comment)?;
    let doc_string = get_doc_string_text_term(t, doc_comment)?;
    let doc_string =
        slean_init::core_data::init::data::string::extra::string_remove_leading_spaces(doc_string);
    term_modify_env(t, |env| {
        crate::core::rt::compat::map_ext_insert(
            crate::lean_globals::lean::doc_string::extension::DOC_STRING_EXT
                .get()
                .clone(),
            env,
            decl_name,
            doc_string,
            true,
        )
    });
    Ok(())
}

/// `deferredCheckExt.addEntry env c` (its default async mode, unlogged-write check included).
fn add_deferred_check(
    env: lean_types::lean::environment::LeanEnvironment,
    c: DeferredCheck,
) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext = crate::lean_globals::lean::doc_string::deferred_check::DEFERRED_CHECK_EXT
        .get()
        .clone();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::core::rt::compat::persistent_ext_add_entry(
        ext,
        env,
        c,
        &mode,
        lean_types::init::prelude::Name::anonymous(),
        lean_types::compat::write_log_missing(),
    )
}

/// `addVersoDocStringCore declName docs deferred` in `TermElabM`: the docstring recorded, its
/// deferred checks under the declaration.
pub fn add_verso_doc_string_core_term(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    docs: VersoDocString,
    deferred: LArray<DeferredCheck>,
) -> R<()> {
    use lean_types::lean::doc_string::deferred_check::{
        DeferredCheckApi as _, DeferredCheckSite, DeferredCheckSiteApi as _,
    };
    if matches!(
        decl_name.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) {
        return Ok(());
    }
    check_not_imported(t, &decl_name)?;
    term_modify_env(t, |env| {
        let env = crate::core::rt::compat::map_ext_insert(
            crate::lean_globals::lean::doc_string::extension::VERSO_DOC_STRING_EXT
                .get()
                .clone(),
            env,
            decl_name.clone(),
            docs,
            true,
        );
        deferred.iter().fold(env, |env, c| {
            add_deferred_check(
                env,
                c.clone()
                    .with_site(DeferredCheckSite::decl(decl_name.clone())),
            )
        })
    });
    Ok(())
}

/// `addVersoModDocStringCore docs deferred` in `TermElabM`: the snippet added to the module's
/// Verso docs, its deferred checks under its index.
pub fn add_verso_mod_doc_string_core_term(
    t: &mut TermM<'_>,
    docs: Snippet,
    deferred: LArray<DeferredCheck>,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_containers::persistent_array::PersistentArrayExt as _;
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::doc_string::deferred_check::{
        DeferredCheckApi as _, DeferredCheckSite, DeferredCheckSiteApi as _,
    };
    use lean_types::lean::doc_string::extension::VersoModuleDocsApi as _;
    let env = t.inner().inner().env();
    let main = crate::parser::safe::doc_extension::rest::get_main_module_doc(env.clone());
    if !crate::data::data::persistent_array::is_empty(::lean_obj::Value::cast_ref(
        ::lean_obj::Value::as_obj(&main),
    )) {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(ls(
            "Can't add Verso-format module docs because there is already Markdown-format content present.",
        ));
        return term_throw_error(t, msg);
    }
    let n = Nat::small(
        crate::parser::safe::doc_extension::rest::get_main_verso_module_docs(env.clone())
            .snippets()
            .size(),
    );
    match crate::parser::safe::doc_extension::rest::add_verso_module_doc_snippet(env, docs).view() {
        ExceptView::Error { a0: e } => {
            use lean_types::lean::message::MessageDataApi as _;
            let msg = MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(ls(
                    "Error adding module docs: ",
                )),
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::string_to_message_data_port(e.clone()),
                ),
            );
            term_throw_error(t, msg)
        }
        ExceptView::Ok { a0: env2 } => {
            let env2 = deferred.iter().fold(env2.clone(), |env, c| {
                add_deferred_check(
                    env,
                    c.clone()
                        .with_site(DeferredCheckSite::module_doc(n.clone())),
                )
            });
            term_modify_env(t, |_| env2);
            Ok(())
        }
        _ => unreachable!("an Except is an error or a value"),
    }
}

/// `removeDocStringCore declName` (Lean.DocString.Extension) in `TermElabM`: the declaration's
/// Markdown docstring erased (on the main branch).
pub fn remove_doc_string_core_term(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_containers::tree_map::TreeMapExt as _;
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let env = t.inner().inner().env();
    if crate::env::environment::get_module_idx_for_q(&env, &decl_name)
        .get()
        .is_some()
    {
        let msg = m!(
            "invalid doc string removal, declaration `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "` is in an imported module"
        );
        return term_throw_error(t, msg);
    }
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<
        lean_types::init::prelude::Name,
        LString,
    >;
    // A `MapDeclarationExtension`'s state is the `NameMap` itself.
    let f = Closure::from_fn_with(vec![decl_name.into_obj()], 1, |caps, mut args| {
        let state = NameMap::from_obj(args.pop().expect("one argument"));
        state
            .erase(
                lean_containers::name::quick_cmp,
                lean_types::init::prelude::Name::cast_ref(&caps[0]),
            )
            .into_obj()
    });
    term_modify_env(t, |env| {
        let ext = crate::lean_globals::lean::doc_string::extension::DOC_STRING_EXT
            .get()
            .clone();
        crate::core::rt::compat::persistent_ext_modify_state::<Obj, Obj, Obj>(
            lean_types::lean::environment::PersistentEnvExtension::from_obj(ext.into_obj()),
            env,
            f.into_obj(),
            &AsyncMode::main_only(),
            lean_types::init::prelude::Name::anonymous(),
            true,
            lean_types::compat::write_log_missing(),
        )
    });
    Ok(())
}

/// `addInheritedDocString declName target` (Lean.DocString.Extension) in `TermElabM`: the
/// declaration's docstring taken from `target` (copied when a public declaration inherits a
/// private one's).
pub fn add_inherited_doc_string_term(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    target: lean_types::init::prelude::Name,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::init::core::SumView;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _, Name, NameApi as _};
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let inherit_ext = || {
        crate::lean_globals::lean::doc_string::extension::INHERIT_DOC_STRING_EXT
            .get()
            .clone()
    };
    let find_inherited = |env: lean_types::lean::environment::LeanEnvironment, n: &Name| {
        let ext = inherit_ext();
        let mode =
            lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
                ext.clone().into_obj(),
            )
            .to_env_extension()
            .async_mode()
            .clone();
        let inhabited = Inhabited::mk(Name::anonymous());
        crate::env::env_extension::map_find(
            // v4.37's compiled `MapDeclarationExtension.find?` borrows the instance.
            slean_version::if_else_ge_4_37!({ &inhabited } else { inhabited }),
            &ext,
            env,
            n.clone(),
            &mode,
            lean_types::lean::environment::OLeanLevel::from_repr(1),
        )
    };
    let attr_msg = |suffix: &str| {
        m!(
            "invalid `[inherit_doc]` attribute, declaration `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            suffix
        )
    };
    let env = t.inner().inner().env();
    if crate::env::environment::get_module_idx_for_q(&env, &decl_name)
        .get()
        .is_some()
    {
        return term_throw_error(t, attr_msg("` is in an imported module"));
    }
    if find_inherited(t.inner().inner().env(), &decl_name)
        .get()
        .is_some()
    {
        return term_throw_error(t, attr_msg("` already has an `[inherit_doc]` attribute"));
    }
    if find_inherited(t.inner().inner().env(), &target).get() == Some(&decl_name) {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(ls(
            "invalid `[inherit_doc]` attribute, cycle detected",
        ));
        return term_throw_error(t, msg);
    }
    let is_private = |n: &Name| crate::core::private_name::is_private_name(n);
    let insert_inherit = |t: &mut TermM<'_>| {
        term_modify_env(t, |env| {
            crate::core::rt::compat::map_ext_insert(
                inherit_ext(),
                env,
                decl_name.clone(),
                target.clone(),
                false,
            )
        })
    };
    if !is_private(&decl_name) && is_private(&target) {
        let env = t.inner().inner().env();
        let doc = crate::parser::safe::doc_extension::rest::find_internal_doc_string_q(
            env,
            target.clone(),
            true,
        );
        let doc = lift_io(t, doc)?;
        match doc.get().map(|d| d.view()) {
            Some(SumView::Inl { val: md }) => {
                let md = md.clone();
                term_modify_env(t, |env| {
                    crate::core::rt::compat::map_ext_insert(
                        crate::lean_globals::lean::doc_string::extension::DOC_STRING_EXT
                            .get()
                            .clone(),
                        env,
                        decl_name.clone(),
                        md,
                        false,
                    )
                });
            }
            Some(SumView::Inr { val: verso }) => {
                let verso = verso.clone();
                term_modify_env(t, |env| {
                    crate::core::rt::compat::map_ext_insert(
                        crate::lean_globals::lean::doc_string::extension::VERSO_DOC_STRING_EXT
                            .get()
                            .clone(),
                        env,
                        decl_name.clone(),
                        verso,
                        false,
                    )
                });
            }
            None => insert_inherit(t),
            _ => unreachable!("a Sum is inl or inr"),
        }
    } else {
        insert_inherit(t);
    }
    Ok(())
}
