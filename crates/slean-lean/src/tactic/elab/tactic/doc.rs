//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Doc` (Lean/Elab/Tactic/Doc.lean): the tactic
//! documentation commands (`tactic_extension`, `register_tactic_tag`, `#print tactic tags`) and
//! `allTacticDocs`.
//!
//! A Verso documentation comment is parsed, elaborated and rendered by the docstring track's
//! functions, lifted as Lean does.

use crate::m;
use crate::meta::imports::MetaResult;
use crate::tactic::syntax;
use lean_containers::tree_map::raw as tree;
use lean_obj::{LArray, Obj};
use lean_obj::{LString, LeanStatic, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::environment::PersistentEnvExtension;
use lean_types::lean::environment::{EnvExtensionApi, LeanEnvironment, PersistentEnvExtensionApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::parser::basic::ParserCategory;
use lean_types::monad::CommandM;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

lean_obj::import! {
    // The actions `docCommentMarkdown` lifts: `(Doc.elabBlocks blocks).execForModule` (TermElabM)
    // and `MarkdownM.run' act` (CoreM).
    pap fn elab_blocks(blocks: Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_elabBlocks___boxed" / 11;
    pap fn exec_for_module(alpha: Obj, act: Obj, suggestion_mode: Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_DocM_execForModule___boxed" / 10;
    pap fn markdown_run(act: Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_MarkdownM_run_x27___boxed" / 4;
}

fn parse_verso_doc_string(doc: TSyntax) -> lean_obj::closure::Closure {
    slean_version::if_else_ge_4_36!({
        {
            lean_obj::import! {
                pap fn p(doc: TSyntax) -> lean_obj::closure::Closure = "l_Lean_parseVersoDocString___boxed" / 4;
            }
            p(doc)
        }
    } else {
        {
            lean_obj::import! {
                fn p(
                    x1: Obj,
                    x2: Obj,
                    x3: Obj,
                    x4: Obj,
                    x5: Obj,
                    x6: Obj,
                    x7: Obj,
                    doc: TSyntax,
                ) -> Obj = "l_Lean_parseVersoDocString___redArg";
            }
            let z = Obj::boxed(0);
            lean_obj::closure::Closure::from_obj(p(
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z,
                doc,
            ))
        }
    })
}

/// `docCommentMarkdown doc`: the text of a documentation comment as Markdown. A Verso comment is
/// elaborated and rendered, and when it does not parse, its errors are logged and the text is empty.
fn doc_comment_markdown(c: &mut CommandM<'_>, doc: TSyntax) -> MetaResult<LString> {
    use lean_types::lean::doc_string::extension::{VersoDocString, VersoDocStringApi};
    use lean_types::lean::doc_string::markdown::ToMarkdownApi;
    if !crate::parser::safe::doc_extension::entries::is_verso_doc_comment(&doc) {
        return get_doc_string_text(c, doc);
    }
    let parsed: lean_types::Option<TSyntax> = ::lean_obj::retype(
        crate::elab::command::lift_core_m(c, parse_verso_doc_string(doc).into_obj())?,
    );
    let Some(blocks) = parsed.get() else {
        return Ok(LString::new(""));
    };
    let blocks = slean_version::if_else_ge_4_36!({
        lean_obj::Value::into_obj(crate::parser::safe::doc_constants::get_verso_blocks(blocks))
    } else {
        lean_calls::init::prelude::get_args(Syntax::cast_ref(blocks.as_obj())).into_obj()
    });
    let act = exec_for_module(Obj::boxed(0), elab_blocks(blocks).into_obj(), Obj::boxed(0));
    let r: lean_types::Prod<lean_types::Prod<Obj, Obj>, Obj> =
        ::lean_obj::retype(crate::elab::command::lift_term_elab_m(c, act.into_obj())?);
    let (text, subsections) = (r.fst().fst().clone(), r.fst().snd().clone());
    let v = VersoDocString::mk(Value::from_obj(text), Value::from_obj(subsections));
    let inst =
        crate::lean_globals::lean::doc_string::markdown::INST_TO_MARKDOWN_VERSO_DOC_STRING.get();
    let md = lean_obj::closure::Closure::from_obj(inst.to_markdown().clone()).apply1(v.into_obj());
    ::lean_obj::retype_result(crate::elab::command::lift_core_m(
        c,
        markdown_run(md).into_obj(),
    ))
}

fn throw_at<T>(c: &mut CommandM<'_>, r: &Syntax, msg: MessageData) -> MetaResult<T> {
    crate::elab::syntax::throw_error_at_cmd(c, r, msg)
}

fn throw<T>(c: &mut CommandM<'_>, msg: &str) -> MetaResult<T> {
    crate::elab::syntax::throw_error_cmd(c, crate::tactic::calls::string_to_message_data(msg))
}

fn env(c: &CommandM<'_>) -> LeanEnvironment {
    c.with_state(|s| s.env().clone())
}

/// `modifyEnv (ext.addEntry · b)` (`PersistentEnvExtension.addEntry` with its default
/// arguments: the extension's own async mode, no async declaration, a missing write log).
fn add_entry<A: Value, B: Value, S: Value>(
    c: &mut CommandM<'_>,
    ext: &lean_types::lean::environment::PersistentEnvExtension<A, B, S>,
    b: B,
) {
    let mode = ext.to_env_extension().async_mode().clone();
    c.state().update(|s| {
        let e = s.env().clone();
        s.with_env(crate::core::rt::compat::persistent_ext_add_entry(
            ext.clone(),
            e,
            b,
            &mode,
            crate::tactic::names::anonymous(),
            lean_types::compat::write_log_missing(),
        ))
    });
}

/// `.ofConstName n`.
fn of_const(n: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

/// `elabTacticExtension`: `/-- doc -/ tactic_extension tac` records the documentation comment
/// as an extension of the tactic `tac`'s documentation.
pub fn elab_tactic_extension(c: &mut CommandM<'_>, stx: &Syntax) -> MetaResult<()> {
    if slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        KIND_TACTIC_EXTENSION.get(),
    ) {
        let doc = syntax::arg(stx, 0);
        if slean_init::core_data::init::prelude::syntax_matches_null(
            doc.clone(),
            &lean_obj::Nat::small(0),
        ) {
            // `tactic_extension%$cmd $_`
            return throw_at(
                c,
                &syntax::arg(stx, 1),
                crate::tactic::calls::string_to_message_data("Missing documentation comment"),
            );
        }
        let docs = syntax::arg(&doc, 0);
        let tac = syntax::arg(stx, 2);
        if slean_init::core_data::init::prelude::syntax_matches_null(doc, &lean_obj::Nat::small(1))
            && slean_init::core_data::init::prelude::syntax_is_of_kind(
                docs.clone(),
                KIND_DOC_COMMENT.get(),
            )
            && slean_init::core_data::init::prelude::syntax_is_of_kind(
                tac.clone(),
                KIND_IDENT.get(),
            )
        {
            let tac_name: Name = crate::tactic::elab::deriving::util::cmd::lift_term(
                c,
                vec![tac.clone().into_obj()],
                |t, caps| {
                    crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                        t.inner_mut().inner_mut(),
                        Syntax::cast_ref(&caps[0]).clone(),
                        lean_types::Option::none(),
                    )
                },
            )?;
            if let Some(tgt) = crate::tactic_meta::parser_tactic_doc::alternative_of_tactic(
                env(c),
                tac_name.clone(),
            )
            .get()
            {
                let msg = m!(
                    "`",
                    of_const(&tac_name),
                    "` is an alternative form of `",
                    of_const(tgt),
                    "`"
                );
                return throw_at(c, &tac, msg);
            }
            if !crate::tactic_meta::parser_tactic_doc::entries::is_tactic(env(c), &tac_name) {
                return throw_at(c, &tac, m!("`", of_const(&tac_name), "` is not a tactic"));
            }
            let text = doc_comment_markdown(c, TSyntax::from_obj(docs.into_obj()))?;
            add_entry(
                c,
                crate::lean_globals::lean::parser::tactic::doc::TACTIC_DOC_EXT_EXT.get(),
                lean_types::Prod::new(tac_name, text),
            );
            return Ok(());
        }
    }
    throw(c, "Malformed tactic extension command")
}

/// `elabRegisterTacticTag`: `/-- doc -/ register_tactic_tag tag "User name"` declares a tactic
/// tag, with its documentation.
pub fn elab_register_tactic_tag(c: &mut CommandM<'_>, stx: &Syntax) -> MetaResult<()> {
    const MALFORMED: &str = "Malformed `register_tactic_tag` command";
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        KIND_REGISTER_TACTIC_TAG.get(),
    ) {
        return throw(c, MALFORMED);
    }
    let opt = syntax::arg(stx, 0);
    let doc = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        None
    } else {
        let d = syntax::arg(&opt, 0);
        if !slean_init::core_data::init::prelude::syntax_matches_null(opt, &lean_obj::Nat::small(1))
            || !slean_init::core_data::init::prelude::syntax_is_of_kind(
                d.clone(),
                KIND_DOC_COMMENT.get(),
            )
        {
            return throw(c, MALFORMED);
        }
        Some(d)
    };
    let tag = syntax::arg(stx, 2);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(tag.clone(), KIND_IDENT.get()) {
        return throw(c, MALFORMED);
    }
    let user = syntax::arg(stx, 3);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(user.clone(), KIND_STR.get()) {
        return throw(c, MALFORMED);
    }
    let docstring = match doc {
        None => None,
        Some(d) => Some(doc_comment_markdown(c, TSyntax::from_obj(d.into_obj()))?),
    };
    let tag =
        slean_init::core_data::init::meta::defs::tsyntax_get_id(&TSyntax::from_obj(tag.into_obj()));
    let user = slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(
        user.into_obj(),
    ));
    add_entry(
        c,
        crate::lean_globals::lean::parser::tactic::doc::KNOWN_TACTIC_TAG_EXT.get(),
        lean_types::Prod::new(
            tag,
            lean_types::Prod::new(user, lean_types::Option::from_option(docstring)),
        ),
    );
    Ok(())
}

fn name_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
}

/// `ext.toEnvExtension.getState env |>.importedEntries |>.push
/// ((ext.exportEntriesFn env (ext.getState env)).exported)`: a persistent extension's entries by
/// module, this module's exported ones last (both states read with the default `{}` state, the
/// extension's own async mode and no async declaration).
fn entries_by_module<A: Value, B: Value, S: Value>(
    env: &LeanEnvironment,
    ext: &PersistentEnvExtension<A, B, S>,
) -> Vec<LArray<A>> {
    use lean_types::lean::environment::{OLeanEntriesApi, PersistentEnvExtensionStateApi};
    let mode = ext.to_env_extension().async_mode().clone();
    let dflt = || lean_types::init::prelude::Inhabited::<S>::from_obj(tree::empty());
    let inst: lean_types::init::prelude::Inhabited<
        lean_types::lean::environment::PersistentEnvExtensionState<A, S>,
    > = lean_obj::retype(
        crate::env::environment::inst_inhabited_persistent_env_extension_state(lean_obj::retype(
            dflt(),
        )),
    );
    let st = crate::core::rt::compat::env_ext_get_state_unsafe(
        &inst,
        ext.to_env_extension(),
        env.clone(),
        &mode,
        crate::tactic::names::anonymous(),
        false,
    );
    let mut all: Vec<LArray<A>> = st.imported_entries().iter().cloned().collect();
    let s = crate::core::rt::compat::persistent_ext_get_state(
        dflt(),
        ext,
        env.clone(),
        &mode,
        crate::tactic::names::anonymous(),
        false,
    );
    let r = lean_obj::closure::Closure::from_obj(ext.export_entries_fn().clone())
        .apply(vec![env.clone().into_obj(), s.into_obj()]);
    all.push(
        lean_types::lean::environment::OLeanEntries::<LArray<A>>::from_obj(r)
            .exported()
            .clone(),
    );
    all
}

/// `(parserExtension.getState env).categories.find? `tactic`.
fn tactic_category(env: &LeanEnvironment) -> Option<ParserCategory> {
    use lean_containers::phash_map::PersistentHashMapExt;
    use lean_types::lean::parser::extension::StateApi;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi;
    let ext = crate::lean_globals::lean::parser::extension::PARSER_EXTENSION.get();
    let mode = ext.ext().to_env_extension().async_mode().clone();
    let dflt = lean_types::init::prelude::Inhabited::from_obj(
        crate::lean_globals::lean::parser::extension::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let st = crate::core::rt::compat::scoped_ext_get_state(&dflt, ext, env.clone(), &mode, false);
    let tactic = slean_init::core_data::init::prelude::name_mk_str1(LString::new("tactic"));
    st.categories().find(&tactic).cloned()
}

/// `firstTacticTokens`: the first token of each tactic syntax kind, read from the Pratt parsing
/// tables of the `tactic` category; a custom name (`tactic_name`) wins.
pub fn first_tactic_tokens(env: &LeanEnvironment) -> Obj {
    use lean_types::lean::parser::basic::{ParserCategoryApi, PrattParsingTablesApi};
    let Some(tactics) = tactic_category(env) else {
        return tree::empty();
    };
    let mut first = tree::empty();
    for in_mods in entries_by_module(
        env,
        crate::lean_globals::lean::parser::tactic::doc::TACTIC_NAME_EXT.get(),
    ) {
        for e in in_mods.iter() {
            first = tree::insert(
                &name_cmp,
                first,
                e.fst().clone().into_obj(),
                e.snd().clone().into_obj(),
            );
        }
    }
    let tables = tactics.tables();
    let first = add_first_tokens(&tactics, tables.leading_table(), first);
    add_first_tokens(&tactics, tables.trailing_table(), first)
}

/// `firstTacticTokens` at any monad (`[Monad m] [MonadEnv m]`): `getEnv >>= fun env => pure …`.
pub fn first_tactic_tokens_generic(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi;
    let get_env = menv.get_env().clone();
    let m = crate::tactic::generic::Monad(monad.clone());
    m.bind_with(get_env, vec![monad.into_obj()], |c, env| {
        let m =
            crate::tactic::generic::Monad(lean_types::init::prelude::Monad::from_obj(c[0].clone()));
        m.pure(first_tactic_tokens(&LeanEnvironment::from_obj(env)))
    })
}

/// `firstTacticTokens.addFirstTokens tactics table firsts`: each syntax kind of the category
/// that a parser of `table` (a token map) produces gets that token, unless it has one already.
pub fn add_first_tokens(tactics: &ParserCategory, table: &Obj, firsts: Obj) -> Obj {
    use lean_containers::phash_map::PersistentHashMapExt;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::parser::basic::ParserCategoryApi;
    use lean_types::lean::parser::types::{Parser, ParserApi, ParserInfoApi};
    let dollar = slean_init::core_data::init::prelude::name_mk_str1(LString::new("$"));
    tree::foldl(table, firsts, |firsts, tok, ps| {
        let tok = Name::cast_ref(tok);
        // Skip antiquotes
        if crate::tactic::calls::name_beq(tok, &dollar) {
            return firsts;
        }
        let ps = lean_types::List::<lean_types::Prod<Parser, lean_obj::Nat>>::cast_ref(ps);
        ps.iter().fold(firsts, |firsts, p| {
            let collect =
                lean_obj::closure::Closure::from_obj(p.fst().info().collect_kinds().clone());
            let kinds = PersistentHashMap::<Name, Obj>::from_obj(
                collect.apply(vec![PersistentHashMap::<Name, Obj>::empty().into_obj()]),
            );
            kinds.foldl(firsts, |firsts, k, _| {
                if !tactics.kinds().contains(k) {
                    return firsts;
                }
                let tok = slean_init::core_data::init::data::to_string::name::name_to_string(
                    tok.clone(),
                    false,
                );
                // `firsts.alter k (·.getD tok)`: an existing mapping (a custom name) is kept.
                let old = tree::get_entry(&name_cmp, &firsts, k.as_obj()).map(|(_, v)| v.clone());
                let v = old.unwrap_or_else(|| tok.into_obj());
                tree::insert(&name_cmp, firsts, k.clone().into_obj(), v)
            })
        })
    })
}

fn line() -> MessageData {
    crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::line(),
    )
}

fn text(s: &str) -> MessageData {
    crate::tactic::calls::string_to_message_data(s)
}

/// `showParserName firsts n`: the tactic's custom name, else its first token, else its name, with
/// a hover on the parser declaration.
fn show_parser_name(c: &mut CommandM<'_>, firsts: &Obj, n: &Name) -> MetaResult<MessageData> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::level::{Level, LevelApi};
    let env = env(c);
    // v4.37's `Environment.constants` is no longer an `SMap` (spec 036 FR4): `env.find?` without
    // realizing, which finds the same declarations.
    let found = slean_version::if_else_ge_4_37!({
        crate::env::environment::find(&env, n, true)
    } else {
        {
            let consts = crate::env::environment::constants(env.clone());
            lean_containers::SMapExt::find_prime(&consts, n).cloned()
        }
    });
    let params: lean_types::List<Level> = match found.as_ref() {
        Some(ci) => lean_types::List::from_vec(
            crate::data::vocab::declaration::level_params(ci)
                .iter()
                .map(|p| Level::param(p.clone()))
                .collect(),
        ),
        None => lean_types::List::nil(),
    };
    let custom = crate::parser::safe::tactic_doc::custom_tactic_name_in(env.clone(), &n);
    let tok = match custom {
        Some(s) => Format::text(s),
        None => match tree::get_entry(&name_cmp, firsts, n.as_obj()) {
            Some((_, s)) => Format::text(LString::cast_ref(s).clone()),
            None => Format::text(
                slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
            ),
        },
    };
    let hover = crate::data::vocab::message_inline::hover::with_expr_hover(
        tok,
        Expr::r#const(n.clone(), params),
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        false,
    );
    Ok(m!("`", hover, "`"))
}

/// The keys of a `NameSet` (a tree), in order.
fn name_set_keys(s: &Obj) -> Vec<Name> {
    tree::foldl(s, Vec::new(), |mut v, k, _| {
        v.push(Name::cast_ref(k).clone());
        v
    })
}

/// `elabPrintTacTags`: `#print tactic tags` logs every tactic tag with its documentation and
/// tactics.
pub fn elab_print_tac_tags(c: &mut CommandM<'_>, _stx: &Syntax) -> MetaResult<()> {
    let env = env(c);
    // `mapping`: each tag's tactics.
    let mut mapping = tree::empty();
    for arr in entries_by_module(
        &env,
        crate::lean_globals::lean::parser::tactic::doc::TACTIC_TAG_EXT.get(),
    ) {
        for e in arr.iter() {
            let (tac, tag) = (e.fst(), e.snd());
            let set = tree::get_entry(&name_cmp, &mapping, tag.as_obj())
                .map(|(_, s)| s.clone())
                .unwrap_or_else(|| {
                    crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
                        .get()
                        .clone()
                        .into_obj()
                });
            let set = crate::data::data::name_map::basic::name_set_insert(
                lean_obj::Value::from_obj(set),
                tac.clone(),
            );
            mapping = tree::insert(&name_cmp, mapping, tag.clone().into_obj(), set.into_obj());
        }
    }
    let firsts = first_tactic_tokens(&env);
    let show_docs = |d: Option<&LString>| -> MessageData {
        match d {
            None => crate::lean_globals::lean::message::NIL.get().clone(),
            Some(d) => {
                let lines: Vec<MessageData> = d.as_str().split('\n').map(text).collect();
                m!(
                    line(),
                    crate::data::vocab::message::message_join_sep(
                        lean_types::List::from_vec(lines),
                        line()
                    )
                )
            }
        }
    };
    let tags = lean_types::List::<
        lean_types::Prod<Name, lean_types::Prod<LString, lean_types::Option<LString>>>,
    >::from_obj(
        crate::parser::safe::tactic_doc::enumerate_entries::all_tags_with_info_in(env.clone()),
    );
    let mut descrs = Vec::new();
    for t in tags.iter() {
        let (name, user, docs) = (t.fst(), t.snd().fst(), t.snd().snd().get());
        // `showTactics name`
        let tactics = match tree::get_entry(&name_cmp, &mapping, name.as_obj()) {
            None => crate::lean_globals::lean::message::NIL.get().clone(),
            Some((_, tacs)) => {
                let mut tacs = name_set_keys(tacs);
                if tacs.is_empty() {
                    crate::lean_globals::lean::message::NIL.get().clone()
                } else {
                    let key = |n: &Name| {
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            n.clone(),
                            true,
                        )
                        .as_str()
                        .to_string()
                    };
                    tacs.sort_by_cached_key(key);
                    let mut shown = Vec::with_capacity(tacs.len());
                    for tac in &tacs {
                        shown.push(show_parser_name(c, &firsts, tac)?);
                    }
                    m!(
                        line(),
                        crate::data::vocab::message::message_join_sep(
                            lean_types::List::from_vec(shown),
                            text(", ")
                        )
                    )
                }
            }
        };
        let name_s =
            slean_init::core_data::init::data::to_string::name::name_to_string(name.clone(), true);
        let user_part = if name_s.as_str() != user.as_str() {
            m!(" — \"", text(user.as_str()), "\"")
        } else {
            crate::lean_globals::lean::message::NIL.get().clone()
        };
        let body = m!(
            m!(
                "`",
                crate::data::vocab::message::message_of_name(name.clone()),
                "`"
            ),
            user_part,
            show_docs(docs),
            tactics
        );
        descrs.push(m!("• ", crate::data::vocab::message::nest_d(body)));
    }
    let list = crate::data::vocab::message::nest_d(m!(
        line(),
        crate::data::vocab::message::message_join_sep(lean_types::List::from_vec(descrs), line())
    ));
    crate::core::rt::log::log_info(c, m!("Available tags: ", list))?;
    Ok(())
}

/// `allTacticDocs includeUnnamed`: the documentation of every canonical tactic.
pub fn all_tactic_docs(
    m: &mut MetaM<'_>,
    include_unnamed: bool,
) -> MetaResult<LArray<lean_types::lean::elab::tactic::doc::TacticDoc>> {
    use lean_containers::phash_map::PersistentHashMapExt;
    use lean_types::lean::elab::tactic::doc::{TacticDoc, TacticDocApi};
    use lean_types::lean::parser::basic::ParserCategoryApi;
    let env = m.inner().with_state(|s| s.env().clone());
    let mut tac_tags = tree::empty();
    for arr in entries_by_module(
        &env,
        crate::lean_globals::lean::parser::tactic::doc::TACTIC_TAG_EXT.get(),
    ) {
        for e in arr.iter() {
            let (tac, tag) = (e.fst(), e.snd());
            let set = tree::get_entry(&name_cmp, &tac_tags, tac.as_obj())
                .map(|(_, s)| s.clone())
                .unwrap_or_else(|| {
                    crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
                        .get()
                        .clone()
                        .into_obj()
                });
            let set = crate::data::data::name_map::basic::name_set_insert(
                lean_obj::Value::from_obj(set),
                tag.clone(),
            );
            tac_tags = tree::insert(&name_cmp, tac_tags, tac.clone().into_obj(), set.into_obj());
        }
    }
    let Some(tactics) = tactic_category(&env) else {
        return Ok(LArray::new());
    };
    let first_tokens = first_tactic_tokens(&env);
    let kinds: Vec<Name> = tactics.kinds().foldl(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    let mut docs = Vec::new();
    for tac in kinds {
        // Skip noncanonical tactics
        if crate::tactic_meta::parser_tactic_doc::alternative_of_tactic(env.clone(), tac.clone())
            .get()
            .is_some()
        {
            continue;
        }
        let user_name = match tree::get_entry(&name_cmp, &first_tokens, tac.as_obj()) {
            Some((_, n)) => LString::cast_ref(n).clone(),
            None if include_unnamed => {
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    tac.clone(),
                    true,
                )
            }
            None => continue,
        };
        let doc_string = match crate::doc::doc_string::find_doc_string_q(
            env.clone(),
            tac.clone(),
            true,
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            crate::tactic::names::anonymous(),
            lean_types::List::nil(),
        ) {
            Ok(d) => d,
            Err(e) => {
                let msg = crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::text(
                        slean_init::system::init::system::io_error::to_string(e),
                    ),
                );
                let r = {
                    use lean_types::lean::core_m::ContextApi;
                    m.inner().ctx().r#ref().clone()
                };
                return Err(lean_types::lean::exception::ExceptionApi::error(r, msg));
            }
        };
        let tags = tree::get_entry(&name_cmp, &tac_tags, tac.as_obj())
            .map(|(_, s)| s.clone())
            .unwrap_or_else(|| {
                crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
                    .get()
                    .clone()
                    .into_obj()
            });
        let ext_docs = crate::tactic_meta::parser_tactic_doc::get_tactic_extensions_rs(
            env.clone(),
            tac.clone(),
        );
        docs.push(TacticDoc::mk(
            tac,
            user_name,
            lean_obj::Value::from_obj(tags),
            doc_string,
            ext_docs,
        ));
    }
    Ok(LArray::from_vec(docs))
}

static KIND_TACTIC_EXTENSION: LeanStatic<Name> = LeanStatic::new();
static KIND_REGISTER_TACTIC_TAG: LeanStatic<Name> = LeanStatic::new();
static KIND_DOC_COMMENT: LeanStatic<Name> = LeanStatic::new();
static KIND_IDENT: LeanStatic<Name> = LeanStatic::new();
static KIND_STR: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = crate::tactic::elab::deriving::dotted;
    KIND_TACTIC_EXTENSION.set(d(&["Lean", "Parser", "Command", "tactic_extension"]));
    KIND_REGISTER_TACTIC_TAG.set(d(&["Lean", "Parser", "Command", "register_tactic_tag"]));
    KIND_DOC_COMMENT.set(d(&["Lean", "Parser", "Command", "docComment"]));
    KIND_IDENT.set(d(&["ident"]));
    KIND_STR.set(d(&["str"]));
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn doc_comment_markdown(c: &mut CommandM<'_>, doc: TSyntax) -> MetaResult<LString> {
        crate::tactic::init_ports();
        super::doc_comment_markdown(c, doc)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.tactic_extension",
        decl = "Lean.Elab.Tactic.Doc.elabTacticExtension",
        lean_src = "Lean/Elab/Tactic/Doc.lean:17",
        range = "17:43-30:56",
        selection = "17:47-17:66"
    )]
    pub fn elab_tactic_extension(c: &mut CommandM<'_>, stx: Syntax) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::elab_tactic_extension(c, &stx)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.register_tactic_tag",
        decl = "Lean.Elab.Tactic.Doc.elabRegisterTacticTag",
        lean_src = "Lean/Elab/Tactic/Doc.lean:32",
        range = "32:46-36:61",
        selection = "32:50-32:71"
    )]
    pub fn elab_register_tactic_tag(c: &mut CommandM<'_>, stx: Syntax) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::elab_register_tactic_tag(c, &stx)
    }

    /// Displays all available tactic tags, with documentation.
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.printTacTags",
        decl = "Lean.Elab.Tactic.Doc.elabPrintTacTags",
        lean_src = "Lean/Elab/Tactic/Doc.lean:98",
        doc,
        range = "98:37-130:17",
        selection = "98:41-98:57"
    )]
    pub fn elab_print_tac_tags(c: &mut CommandM<'_>, stx: &Syntax) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::elab_print_tac_tags(c, stx)
    }

    pub fn all_tactic_docs(
        m: &mut MetaM<'_>,
        include_unnamed: bool,
    ) -> MetaResult<LArray<lean_types::lean::elab::tactic::doc::TacticDoc>> {
        crate::tactic::init_ports();
        super::all_tactic_docs(m, include_unnamed)
    }

    pub fn first_tactic_tokens(
        monad: lean_types::init::prelude::Monad<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
    ) -> Obj {
        crate::tactic::init_ports();
        super::first_tactic_tokens_generic(monad, menv)
    }

    pub fn add_first_tokens(tactics: ParserCategory, table: Obj, firsts: Obj) -> Obj {
        crate::tactic::init_ports();
        super::add_first_tokens(&tactics, &table, firsts)
    }
}

/// `getDocStringText doc` at `CommandElabM`: the text of the comment's body, or an error at `doc`.
fn get_doc_string_text(
    c: &mut CommandM<'_>,
    doc: TSyntax,
) -> core::result::Result<LString, Exception> {
    let raw = doc.raw().clone();
    if let Some(text) = crate::parser::safe::doc_extension::extract_doc_string_text(&raw) {
        return Ok(text);
    }
    crate::elab::syntax::throw_error_at_cmd(
        c,
        &raw,
        crate::m!(
            "unexpected doc string",
            crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(&raw))
        ),
    )
}

/// `` `Lean.Parser.Command.commentBody ``.
fn comment_body_kind() -> Name {
    ["Lean", "Parser", "Command", "commentBody"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}
