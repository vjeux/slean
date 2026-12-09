//! Port of Lean v4.36.0's `src/Lean/Parser/Extension.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: token tables, parser categories and the parser extension's
//! entries (what import replays for every parser, token and kind). The attribute handlers, the
//! alias registry, descriptor compilation and the builtin registration functions stay compiled.

#![forbid(unsafe_code)]

use super::basic as b;
use lean_containers::phash_map::PersistentHashMapExt;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, Name};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::trie::Trie;
use lean_types::lean::parser::basic::{
    LeadingIdentBehavior, ParserCategory, ParserCategoryApi, PrattParsingTables,
    PrattParsingTablesApi,
};
use lean_types::lean::parser::extension::{Entry, EntryView, State, StateApi};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// `ParserCategories`: `PersistentHashMap Name ParserCategory`.
pub type ParserCategories = PersistentHashMap<Name, ParserCategory>;
/// `SyntaxNodeKindSet`: `PersistentHashMap SyntaxNodeKind Unit`.
pub type SyntaxNodeKindSet = PersistentHashMap<Name, Obj>;

fn error<T: Value>(msg: String) -> Except<LString, T> {
    Except::error(LString::new(&msg))
}

fn name_to_string(n: &Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `throwParserCategoryAlreadyDefined catName`'s message.
fn category_already_defined(cat_name: &Name) -> String {
    format!(
        "parser category `{}` has already been defined",
        name_to_string(cat_name)
    )
}

/// `throwUnknownParserCategory catName`'s message.
fn unknown_category(cat_name: &Name) -> String {
    format!("unknown parser category `{}`", name_to_string(cat_name))
}

/// `addParserCategoryCore categories catName initial`.
pub fn add_parser_category_core(
    categories: ParserCategories,
    cat_name: Name,
    initial: ParserCategory,
) -> Except<LString, ParserCategories> {
    if categories.contains(&cat_name) {
        error(category_already_defined(&cat_name))
    } else {
        Except::ok(categories.insert(cat_name, initial))
    }
}

/// `addTokenConfig tokens tk`.
pub fn add_token_config(tokens: Trie<LString>, tk: &LString) -> Except<LString, Trie<LString>> {
    if tk.as_str().is_empty() {
        return error("invalid empty symbol".into());
    }
    match lean_calls::lean::data::trie::find_q(&tokens, tk).get() {
        None => Except::ok(lean_calls::lean::data::trie::insert(tokens, tk, tk.clone())),
        Some(_) => Except::ok(tokens),
    }
}

/// `tks.map Name.mkSimple |>.eraseDups`: the first occurrence of each, in order.
fn token_names(tks: &List<LString>) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::new();
    for tk in tks.iter() {
        let n = Name::str(Name::anonymous(), tk.clone());
        if !out.contains(&n) {
            out.push(n);
        }
    }
    out
}

/// The first tokens a parser's info names, if it names any.
fn first_token_list(p: &Parser) -> Option<List<LString>> {
    match p.info().first_tokens().view() {
        FirstTokensView::Tokens { a0 } | FirstTokensView::OptTokens { a0 } => Some(a0.clone()),
        _ => None,
    }
}

fn entry(p: &Parser, prio: &Nat) -> Obj {
    Prod::new(p.clone(), prio.clone()).into_obj()
}

/// `addLeadingParser categories catName declName p prio`.
pub fn add_leading_parser(
    categories: ParserCategories,
    cat_name: &Name,
    decl_name: &Name,
    p: &Parser,
    prio: &Nat,
) -> Except<LString, ParserCategories> {
    let Some(cat) = categories.find(cat_name).cloned() else {
        return error(unknown_category(cat_name));
    };
    let kinds = cat.kinds().clone().insert(decl_name.clone(), Obj::boxed(0));
    let tables = cat.tables().clone();
    let tables = match first_token_list(p) {
        Some(tks) => token_names(&tks).into_iter().fold(tables, |tables, tk| {
            let leading = tables.leading_table().clone();
            let tables = tables.with_leading_table(Obj::boxed(0));
            tables.with_leading_table(b::token_map_insert(leading, tk, entry(p, prio)))
        }),
        None => {
            let ps = List::cons(
                Prod::new(p.clone(), prio.clone()),
                tables.leading_parsers().clone(),
            );
            tables.with_leading_parsers(ps)
        }
    };
    let cat = cat.with_kinds(kinds).with_tables(tables);
    Except::ok(categories.insert(cat_name.clone(), cat))
}

/// `addTrailingParserAux tables p prio`.
pub fn add_trailing_parser_aux(
    tables: PrattParsingTables,
    p: &Parser,
    prio: &Nat,
) -> PrattParsingTables {
    match first_token_list(p) {
        Some(tks) => token_names(&tks).into_iter().fold(tables, |tables, tk| {
            let trailing = tables.trailing_table().clone();
            let tables = tables.with_trailing_table(Obj::boxed(0));
            tables.with_trailing_table(b::token_map_insert(trailing, tk, entry(p, prio)))
        }),
        None => {
            let ps = List::cons(
                Prod::new(p.clone(), prio.clone()),
                tables.trailing_parsers().clone(),
            );
            tables.with_trailing_parsers(ps)
        }
    }
}

/// `addTrailingParser categories catName declName p prio`.
pub fn add_trailing_parser(
    categories: ParserCategories,
    cat_name: &Name,
    decl_name: &Name,
    p: &Parser,
    prio: &Nat,
) -> Except<LString, ParserCategories> {
    let Some(cat) = categories.find(cat_name).cloned() else {
        return error(unknown_category(cat_name));
    };
    let kinds = cat.kinds().clone().insert(decl_name.clone(), Obj::boxed(0));
    let tables = add_trailing_parser_aux(cat.tables().clone(), p, prio);
    let cat = cat.with_kinds(kinds).with_tables(tables);
    Except::ok(categories.insert(cat_name.clone(), cat))
}

/// `addParser categories catName declName leading p prio`.
pub fn add_parser(
    categories: ParserCategories,
    cat_name: &Name,
    decl_name: &Name,
    leading: bool,
    p: &Parser,
    prio: &Nat,
) -> Except<LString, ParserCategories> {
    if leading {
        add_leading_parser(categories, cat_name, decl_name, p, prio)
    } else {
        add_trailing_parser(categories, cat_name, decl_name, p, prio)
    }
}

/// `addParserTokens tokenTable info`: `info.collectTokens []` folded with `addTokenConfig`.
pub fn add_parser_tokens(
    token_table: Trie<LString>,
    info: &ParserInfo,
) -> Except<LString, Trie<LString>> {
    use lean_types::init::prelude::ExceptView;
    let collect = lean_obj::closure::Closure::from_obj(info.collect_tokens().clone());
    let new_tokens = List::<LString>::from_obj(collect.apply1(List::<LString>::nil().into_obj()));
    let mut tokens = token_table;
    for tk in new_tokens.iter() {
        match add_token_config(tokens, tk).view() {
            ExceptView::Ok { a0 } => tokens = a0.clone(),
            ExceptView::Error { a0 } => return Except::error(a0.clone()),
        }
    }
    Except::ok(tokens)
}

/// `ParserExtension.addEntryImpl s e`.
pub fn add_entry_impl(s: State, e: &Entry) -> State {
    use lean_types::init::prelude::ExceptView;
    match e.view() {
        EntryView::Token { val } => match add_token_config(s.tokens().clone(), val).view() {
            ExceptView::Ok { a0 } => s.with_tokens(a0.clone()),
            ExceptView::Error { a0 } => panic!("ParserExtension.addEntryImpl: {}", a0.as_str()),
        },
        EntryView::Kind { val } => {
            let kinds = s.kinds().clone().insert(val.clone(), Obj::boxed(0));
            s.with_kinds(kinds)
        }
        EntryView::Category {
            cat_name,
            decl_name,
            behavior,
        } => {
            if s.categories().contains(cat_name) {
                s
            } else {
                let cat = ParserCategory::mk(
                    decl_name.clone(),
                    PersistentHashMapExt::empty(),
                    empty_tables(),
                    behavior,
                );
                let categories = s.categories().clone().insert(cat_name.clone(), cat);
                s.with_categories(categories)
            }
        }
        EntryView::Parser {
            cat_name,
            decl_name,
            leading,
            p,
            prio,
        } => {
            match add_parser(
                s.categories().clone(),
                cat_name,
                decl_name,
                leading,
                p,
                prio,
            )
            .view()
            {
                ExceptView::Ok { a0 } => s.with_categories(a0.clone()),
                ExceptView::Error { a0 } => {
                    panic!("ParserExtension.addEntryImpl: {}", a0.as_str())
                }
            }
        }
        EntryView::_Phantom(never, _) => match never {},
    }
}

/// `{}`: empty Pratt parsing tables.
fn empty_tables() -> PrattParsingTables {
    use lean_containers::tree_map::TreeMapExt;
    let empty = || {
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, List<Obj>>::empty().into_obj()
    };
    PrattParsingTables::mk(empty(), List::nil(), empty(), List::nil())
}

/// `getParserCategory? env catName` over the extension's state.
pub fn get_parser_category(
    categories: &ParserCategories,
    cat_name: &Name,
) -> LOption<ParserCategory> {
    match categories.find(cat_name) {
        Some(c) => LOption::some(c.clone()),
        None => LOption::none(),
    }
}

/// `leadingIdentBehavior env catName` over the extension's state.
pub fn leading_ident_behavior(
    categories: &ParserCategories,
    cat_name: &Name,
) -> LeadingIdentBehavior {
    match categories.find(cat_name) {
        None => LeadingIdentBehavior::Default,
        Some(cat) => cat.behavior(),
    }
}

// ---------------------------------------------------------------------------------------------
// The extension's state in an environment

use lean_types::lean::environment::LeanEnvironment;

/// `parserExtension.getState env`.
pub fn ext_state(env: &LeanEnvironment) -> State {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi;
    let ext = lean_calls::lean::parser::extension::PARSER_EXTENSION.get();
    let inh = lean_calls::lean::parser::extension::INST_INHABITED_STATE.get();
    let async_mode = ext.ext().to_env_extension().async_mode();
    lean_calls::lean::scoped_env_extension::get_state(inh, ext, env.clone(), async_mode, false)
}

/// `getTokenTable env`.
pub fn get_token_table(env: &LeanEnvironment) -> Trie<LString> {
    ext_state(env).tokens().clone()
}

/// `getParserCategory? env catName`.
pub fn get_parser_category_env(env: &LeanEnvironment, cat_name: &Name) -> LOption<ParserCategory> {
    get_parser_category(ext_state(env).categories(), cat_name)
}

/// `isParserCategory env catName`.
pub fn is_parser_category(env: &LeanEnvironment, cat_name: &Name) -> bool {
    ext_state(env).categories().contains(cat_name)
}

/// `leadingIdentBehavior env catName`.
pub fn leading_ident_behavior_env(env: &LeanEnvironment, cat_name: &Name) -> LeadingIdentBehavior {
    leading_ident_behavior(ext_state(env).categories(), cat_name)
}

/// `getSyntaxNodeKinds env`: the kinds consed onto `[]` in the set's fold order.
pub fn get_syntax_node_kinds(env: &LeanEnvironment) -> List<Name> {
    let st = ext_state(env);
    st.kinds()
        .foldl(List::nil(), |ks, k, _| List::cons(k.clone(), ks))
}

/// `addSyntaxNodeKind env k`.
pub fn add_syntax_node_kind(env: LeanEnvironment, k: Name) -> LeanEnvironment {
    use lean_types::lean::parser::extension::EntryApi;
    let ext = lean_calls::lean::parser::extension::PARSER_EXTENSION
        .get()
        .clone();
    lean_calls::lean::scoped_env_extension::add_entry(ext, env, Entry::kind(k))
}

/// `mkParserState input`: `{ cache := initCacheForInput input }`.
pub fn mk_parser_state(input: &LString) -> ParserState {
    ParserState::mk(
        super::types::stack_empty(),
        Nat::small(0),
        super::types::pos(0),
        super::types::init_cache_for_input(input),
        LOption::none(),
        lean_obj::LArray::new(),
    )
}

/// `mkCategoryAntiquotParser kind`: `mkAntiquot kind.toString kind (isPseudoKind := true)`.
pub fn mk_category_antiquot_parser(kind: &Name) -> Parser {
    let s = lean_calls::init::data::to_string::name::to_string(kind.clone(), true);
    b::mk_antiquot(&s, kind, true, true)
}

/// `categoryParserFnImpl catName ctx s`.
pub fn category_parser_fn_impl(
    cat_name: &Name,
    ctx: &ParserContext,
    s: ParserState,
) -> ParserState {
    // temporary Hack
    let cat_name = if *cat_name == b::name(&["syntax"]) {
        b::name(&["stx"])
    } else {
        cat_name.clone()
    };
    let env = ctx
        .to_parser_context_core()
        .to_parser_module_context()
        .env();
    let st = ext_state(env);
    match st.categories().find(&cat_name) {
        Some(cat) => {
            let antiquot = b::pfn(&mk_category_antiquot_parser(&cat_name));
            b::pratt_parser(
                &cat_name,
                cat.tables(),
                b::LeadingIdentBehavior::of(cat.behavior() as u8),
                &antiquot,
                ctx,
                s,
            )
        }
        None => super::types::mk_unexpected_error(
            s,
            LString::new(&format!(
                "unknown parser category '{}'",
                name_to_string(&cat_name)
            )),
            List::nil(),
            true,
        ),
    }
}

/// `getParserPriority args`.
pub fn get_parser_priority(args: &lean_types::init::prelude::Syntax) -> Except<LString, Nat> {
    let a = b::node_args(args);
    match a.len() {
        0 => Except::ok(Nat::small(0)),
        1 => {
            let arg = a.get(0).cloned().expect("one argument");
            match lean_calls::init::meta::defs::is_nat_lit_q(&arg).get() {
                Some(prio) => Except::ok(prio.clone()),
                None => {
                    let shown = lean_calls::init::data::format::syntax::format_stx(
                        arg,
                        LOption::none(),
                        false,
                    );
                    let shown = lean_calls::init::data::format::basic::pretty(
                        shown,
                        &Nat::small(120),
                        Nat::small(0),
                        Nat::small(0),
                    );
                    error(format!(
                        "Invalid parser attribute: Numeral expected, but found `{}`",
                        shown.as_str()
                    ))
                }
            }
        }
        _ => error("Invalid parser attribute: No argument or numeral expected".into()),
    }
}
