//! Port of Lean v4.37.0's `src/Lean/Parser/Extension.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: token tables, parser categories, the parser extension's
//! entries (what import replays for every parser, token and kind; an imported parser is compiled
//! on first use), the alias registry, descriptor compilation, the parser attributes and the builtin
//! registration functions.

#![forbid(unsafe_code)]

use super::basic as b;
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
use slean_rt::containers::phash_map::PersistentHashMapExt;

/// `ParserCategories`: `PersistentHashMap Name ParserCategory`.
pub type ParserCategories = PersistentHashMap<Name, ParserCategory>;
/// `SyntaxNodeKindSet`: `PersistentHashMap SyntaxNodeKind Unit`.
pub type SyntaxNodeKindSet = PersistentHashMap<Name, Obj>;

fn error<T: Value>(msg: String) -> Except<LString, T> {
    Except::error(LString::new(&msg))
}

/// A Rust `Result` as Lean's `Except String`.
fn except_of<T: Value>(r: Result<T, String>) -> Except<LString, T> {
    match r {
        Ok(v) => Except::ok(v),
        Err(e) => error(e),
    }
}

fn name_to_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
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
    match crate::data::data::trie::find_q(
        ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(&tokens)),
        tk,
    )
    .get()
    {
        None => Except::ok(::lean_obj::retype(crate::data::data::trie::insert(
            ::lean_obj::retype(tokens),
            tk,
            ::lean_obj::retype(tk.clone()),
        ))),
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
/// `ParserExtension.State`'s object fields, in its constructor's order.
const TOKENS_FIELD: usize = 0;
const KINDS_FIELD: usize = 1;
const CATEGORIES_FIELD: usize = 2;

/// `{ s with f := g s.f }` for object field `i`, updated in place: the field taken out of `s`
/// (copied first when shared), so an exclusive table's insert does not copy it, as compiled
/// code's reset/reuse.
fn modify_field(s: State, i: usize, g: impl FnOnce(Obj) -> Obj) -> State {
    let mut o = s.into_obj();
    {
        let mut m = o.make_mut().expect("a ParserExtension.State");
        let v = m.take(i);
        m.set(i, g(v));
    }
    State::from_obj(o)
}

pub fn add_entry_impl(s: State, e: &Entry) -> State {
    use lean_types::init::prelude::ExceptView;
    match e.view() {
        EntryView::Token { val } => modify_field(s, TOKENS_FIELD, |t| {
            match add_token_config(Trie::from_obj(t), val).view() {
                ExceptView::Ok { a0 } => a0.clone().into_obj(),
                ExceptView::Error { a0 } => {
                    panic!("ParserExtension.addEntryImpl: {}", a0.as_str())
                }
            }
        }),
        EntryView::Kind { val } => modify_field(s, KINDS_FIELD, |k| {
            PersistentHashMap::<Name, Obj>::from_obj(k)
                .insert(val.clone(), Obj::boxed(0))
                .into_obj()
        }),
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
                modify_field(s, CATEGORIES_FIELD, |c| {
                    ParserCategories::from_obj(c)
                        .insert(cat_name.clone(), cat)
                        .into_obj()
                })
            }
        }
        EntryView::Parser {
            cat_name,
            decl_name,
            leading,
            p,
            prio,
        } => modify_field(s, CATEGORIES_FIELD, |c| {
            match add_parser(
                ParserCategories::from_obj(c),
                cat_name,
                decl_name,
                leading,
                p,
                prio,
            )
            .view()
            {
                ExceptView::Ok { a0 } => a0.clone().into_obj(),
                ExceptView::Error { a0 } => {
                    panic!("ParserExtension.addEntryImpl: {}", a0.as_str())
                }
            }
        }),
        EntryView::_Phantom(never, _) => match never {},
    }
}

/// `{}`: empty Pratt parsing tables.
fn empty_tables() -> PrattParsingTables {
    use slean_rt::containers::tree_map::TreeMapExt;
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

/// `parserExtension.getState env` without the scoped TLS cache.
fn ext_state_uncached(env: &LeanEnvironment) -> State {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi;
    let ext = crate::lean_globals::lean::parser::extension::PARSER_EXTENSION.get();
    let inh = crate::lean_globals::lean::parser::extension::INST_INHABITED_STATE.get();
    let async_mode = ext.ext().to_env_extension().async_mode();
    crate::env::typed::scoped_ext_get_state(inh, ext, env.clone(), async_mode, false)
}

struct CachedCat {
    name: Name,
    cat: ParserCategory,
    antiquot: Closure,
}

struct ScopedParserCache {
    env_addr: usize,
    state: State,
    cats: Vec<CachedCat>,
}

std::thread_local! {
    /// Active `parse_command` scoped caches (innermost last): `env_addr` is kept alive by the
    /// enclosing `parse_command` borrow and popped on `Drop`, so no `LeanEnvironment` is retained
    /// after parsing finishes.
    static PARSER_ENV_CACHE: std::cell::RefCell<Vec<ScopedParserCache>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Runs `f` with `env`'s `parserExtension` state and resolved parser categories cached in a
/// scoped thread-local slot for the duration of `parse_command`.
pub(crate) fn with_cached_env<R>(env: &LeanEnvironment, f: impl FnOnce() -> R) -> R {
    let env_addr = env.as_obj().addr();
    let already_top = PARSER_ENV_CACHE.with(|c| {
        c.borrow()
            .last()
            .is_some_and(|top| top.env_addr == env_addr)
    });
    if already_top {
        return f();
    }
    let state = ext_state_uncached(env);
    PARSER_ENV_CACHE.with(|c| {
        c.borrow_mut().push(ScopedParserCache {
            env_addr,
            state,
            cats: Vec::with_capacity(8),
        })
    });
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            PARSER_ENV_CACHE.with(|c| {
                c.borrow_mut().pop();
            });
        }
    }
    let _pop = Pop;
    f()
}

/// `parserExtension.getState env`.
pub fn ext_state(env: &LeanEnvironment) -> State {
    let env_addr = env.as_obj().addr();
    if let Some(st) = PARSER_ENV_CACHE.with(|c| {
        let c = c.borrow();
        let top = c.last()?;
        (top.env_addr == env_addr).then(|| top.state.clone())
    }) {
        return st;
    }
    ext_state_uncached(env)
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

/// `getSyntaxNodeKindCategories env kind` (Lean v4.37.0): the parser categories with a parser for
/// the syntax node kind `kind`, in the category map's iteration order.
pub fn get_syntax_node_kind_categories(
    env: &LeanEnvironment,
    kind: &Name,
) -> lean_obj::LArray<Name> {
    let st = ext_state(env);
    let cats = st
        .categories()
        .foldl(Vec::new(), |mut cats, cat_name, cat| {
            if cat.kinds().contains(kind) {
                cats.push(cat_name.clone());
            }
            cats
        });
    lean_obj::LArray::from_vec(cats)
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
    let ext = crate::lean_globals::lean::parser::extension::PARSER_EXTENSION
        .get()
        .clone();
    crate::env::scoped_env_extension::add_entry(ext, env, Entry::kind(k))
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
    let s = slean_init::core_data::init::data::to_string::name::name_to_string(kind.clone(), true);
    b::mk_antiquot(&s, kind, true, true)
}

/// `syntax` and `stx`, the category names `categoryParserFnImpl` maps (persistent statics).
static SYNTAX_CAT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| b::name(&["syntax"]));
static STX_CAT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| b::name(&["stx"]));

/// The category antiquotation parsers' functions, by category name: `mkCategoryAntiquotParserFn
/// catName` depends on the name alone, so it is built once per category instead of on every
/// `categoryParser` call (multi-threaded objects, shared by every thread).
static CATEGORY_ANTIQUOT_FNS: std::sync::Mutex<
    Vec<(lean_obj::Shared<Name>, lean_obj::Shared<Closure>)>,
> = std::sync::Mutex::new(Vec::new());

/// `mkCategoryAntiquotParserFn catName`, memoized.
fn category_antiquot_fn(cat_name: &Name) -> Closure {
    let mut fns = CATEGORY_ANTIQUOT_FNS
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    if let Some((_, f)) = fns.iter().find(|(n, _)| n.get() == cat_name) {
        return f.clone().into_inner();
    }
    let f = lean_obj::Shared::new(b::pfn(&mk_category_antiquot_parser(cat_name)));
    fns.push((lean_obj::Shared::new(cat_name.clone()), f.clone()));
    f.into_inner()
}

/// `categoryParserFnImpl catName ctx s`.
pub fn category_parser_fn_impl(
    cat_name: &Name,
    ctx: &ParserContext,
    s: ParserState,
) -> ParserState {
    // temporary Hack
    let cat_name_ref = if cat_name == SYNTAX_CAT.get() {
        STX_CAT.get()
    } else {
        cat_name
    };
    let env = ctx
        .to_parser_context_core()
        .to_parser_module_context()
        .env();
    let env_addr = env.as_obj().addr();
    // Fast path: resolve `(ParserCategory, antiquot Closure)` from the scoped `parse_command` cache
    // without touching `scoped_env_extension`, `PersistentHashMap`, or `CATEGORY_ANTIQUOT_FNS`'s
    // global mutex.
    let cached = PARSER_ENV_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        let top = c.last_mut()?;
        if top.env_addr != env_addr {
            return None;
        }
        if let Some(entry) = top
            .cats
            .iter()
            .find(|e| e.name.as_obj().ptr_eq(cat_name_ref.as_obj()) || &e.name == cat_name_ref)
        {
            return Some(Some((entry.cat.clone(), entry.antiquot.clone())));
        }
        match top.state.categories().find(cat_name_ref) {
            Some(cat) => {
                let cat = cat.clone();
                let antiquot = category_antiquot_fn(cat_name_ref);
                top.cats.push(CachedCat {
                    name: cat_name_ref.clone(),
                    cat: cat.clone(),
                    antiquot: antiquot.clone(),
                });
                Some(Some((cat, antiquot)))
            }
            None => Some(None),
        }
    });
    let resolved = match cached {
        Some(r) => r,
        None => {
            let st = ext_state_uncached(env);
            st.categories()
                .find(cat_name_ref)
                .map(|cat| (cat.clone(), category_antiquot_fn(cat_name_ref)))
        }
    };
    match resolved {
        Some((cat, antiquot)) => b::pratt_parser(
            cat_name_ref,
            cat.tables(),
            b::LeadingIdentBehavior::of(cat.behavior() as u8),
            &antiquot,
            ctx,
            s,
        ),
        None => super::types::mk_unexpected_error(
            s,
            LString::new(&format!(
                "unknown parser category '{}'",
                name_to_string(cat_name_ref)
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
            match slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&arg).get() {
                Some(prio) => Except::ok(prio.clone()),
                None => {
                    let shown =
                        slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                            arg,
                            LOption::none(),
                            false,
                        );
                    let shown = slean_init::core_data::init::data::format::basic::pretty(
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

// ---------------------------------------------------------------------------------------------
// Part 2: `open` and `set_option` inside parsers, parser-name resolution and `parserOfStackFn`
// (lines 605-800)

use lean_obj::closure::Closure;
use lean_types::init::prelude::{NameApi, Syntax, SyntaxView};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclApi};
use lean_types::lean::environment::LeanEnvironment as Env;
use lean_types::lean::parser::extension::{ParserResolution, ParserResolutionApi};

fn module_ctx(c: &ParserContextCore) -> &ParserModuleContext {
    c.to_parser_module_context()
}

/// `adaptUncacheableContextFn f p c s` with a Rust context update.
fn adapt_uncacheable(
    f: impl FnOnce(ParserContextCore) -> ParserContextCore,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    super::types::with_reset_cache_fn(
        |c, s| {
            let core = f(c.to_parser_context_core().clone());
            super::types::run(p, &ParserContext::mk(core), s)
        },
        c,
        s,
    )
}

fn kind_is(stx: &Syntax, parts: &[&str]) -> bool {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()) == b::name(parts)
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

/// `withNamespaces ids addOpenSimple p` (private): the namespaces opened, their scoped parser
/// entries activated and the token table refreshed.
fn with_namespaces(
    ids: &[Name],
    add_open_simple: bool,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    adapt_uncacheable(
        |core| {
            let mut core = core;
            for id in ids {
                let m = module_ctx(&core).clone();
                let nss = crate::env::resolve_name::resolve_namespace(
                    m.env().clone(),
                    m.curr_namespace().clone(),
                    m.open_decls().clone(),
                    id.clone(),
                );
                let (mut env, mut open_decls) = (m.env().clone(), m.open_decls().clone());
                for ns in nss.iter() {
                    if add_open_simple {
                        open_decls =
                            List::cons(OpenDecl::simple(ns.clone(), List::nil()), open_decls);
                    }
                    let ext = crate::lean_globals::lean::parser::extension::PARSER_EXTENSION
                        .get()
                        .clone();
                    env = crate::env::scoped_env_extension::activate_scoped(
                        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
                        env,
                        ns.clone(),
                    );
                }
                let m = m.with_env(env).with_open_decls(open_decls);
                core = core.with_to_parser_module_context(m);
            }
            let tokens = get_token_table(module_ctx(&core).env());
            core.with_tokens(tokens)
        },
        p,
        c,
        s,
    )
}

fn ids_of(stx: &Syntax) -> Vec<Name> {
    slean_init::core_data::init::prelude::syntax_get_args(stx)
        .iter()
        .map(slean_init::core_data::init::prelude::syntax_get_id)
        .collect()
}

/// `withOpenDeclFnCore openDeclStx p`.
pub fn with_open_decl_fn_core(
    open_decl: &Syntax,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if kind_is(open_decl, &["Lean", "Parser", "Command", "openSimple"]) {
        with_namespaces(&ids_of(&arg(open_decl, 0)), true, p, c, s)
    } else if kind_is(open_decl, &["Lean", "Parser", "Command", "openScoped"]) {
        with_namespaces(&ids_of(&arg(open_decl, 1)), false, p, c, s)
    } else {
        super::types::run(p, c, s)
    }
}

/// `withOpenFn p`: after an `open` command, `p` sees its namespaces.
pub fn with_open_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    if super::types::state_stack_size(&s) > 0 {
        let stx = super::types::stack_back(s.stx_stack());
        if kind_is(&stx, &["Lean", "Parser", "Command", "open"]) {
            return with_open_decl_fn_core(&arg(&stx, 1), p, c, s);
        }
    }
    super::types::run(p, c, s)
}

/// `withOpenDeclFn p`.
pub fn with_open_decl_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    if super::types::state_stack_size(&s) > 0 {
        let stx = super::types::stack_back(s.stx_stack());
        with_open_decl_fn_core(&stx, p, c, s)
    } else {
        super::types::run(p, c, s)
    }
}

/// `optionValueToDataValue? val` (private).
pub fn option_value_to_data_value(val: &Syntax) -> Option<DataValue> {
    if let Some(s) = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(val).get() {
        return Some(DataValue::of_string(s.clone()));
    }
    if let Some(n) = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(val).get() {
        return Some(DataValue::of_nat(n.clone()));
    }
    match val.view() {
        SyntaxView::Atom { val: v, .. } if v.as_str() == "true" => Some(DataValue::of_bool(true)),
        SyntaxView::Atom { val: v, .. } if v.as_str() == "false" => Some(DataValue::of_bool(false)),
        _ => None,
    }
}

/// `withSetOptionValueFnCore nameStx valStx p` (private).
fn with_set_option_value_fn_core(
    name_stx: &Syntax,
    val_stx: &Syntax,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    match option_value_to_data_value(val_stx) {
        Some(v) => {
            let key = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::prelude::syntax_get_id(name_stx),
            );
            adapt_uncacheable(
                |core| {
                    let m = module_ctx(&core).clone();
                    let opts = crate::data::data::options::insert(m.options().clone(), key, v);
                    core.with_to_parser_module_context(m.with_options(opts))
                },
                p,
                c,
                s,
            )
        }
        None => super::types::run(p, c, s),
    }
}

/// `withSetOptionFn p`: after a `set_option` command, `p` sees the option.
pub fn with_set_option_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    if super::types::state_stack_size(&s) > 0 {
        let stx = super::types::stack_back(s.stx_stack());
        if kind_is(&stx, &["Lean", "Parser", "Command", "set_option"]) {
            return with_set_option_value_fn_core(&arg(&stx, 1), &arg(&stx, 3), p, c, s);
        }
    }
    super::types::run(p, c, s)
}

/// `withSetOptionValueFn p`: the option named three entries down the stack, valued by the top.
pub fn with_set_option_value_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let sz = super::types::state_stack_size(&s);
    if sz >= 3 {
        let name_stx = super::types::stack_get(s.stx_stack(), sz - 3);
        let val_stx = super::types::stack_back(s.stx_stack());
        with_set_option_value_fn_core(&name_stx, &val_stx, p, c, s)
    } else {
        super::types::run(p, c, s)
    }
}

/// `resolveParserNameCore.isParser name`: whether a constant is a parser (`some false`) or a parser
/// descriptor (`some true`).
fn is_parser(env: &Env, n: &Name) -> Option<bool> {
    use lean_types::lean::expr::ExprView;
    let ci = crate::env::environment::find_q(env.clone(), n.clone(), false);
    let ci = ci.get()?;
    let ty = crate::data::vocab::declaration::ci_type(ci);
    match ty.view() {
        ExprView::Const { decl_name, .. } => {
            if *decl_name == b::name(&["Lean", "Parser", "Parser"])
                || *decl_name == b::name(&["Lean", "Parser", "TrailingParser"])
            {
                Some(false)
            } else if *decl_name == b::name(&["Lean", "ParserDescr"])
                || *decl_name == b::name(&["Lean", "TrailingParserDescr"])
            {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `resolveParserNameCore env opts currNamespace openDecls ident` (private).
pub fn resolve_parser_name_core(
    env: &Env,
    opts: &lean_types::lean::data::options::Options,
    curr_ns: &Name,
    open_decls: &List<OpenDecl>,
    ident: &Syntax,
) -> Vec<ParserResolution> {
    use lean_types::init::prelude::PreresolvedView;
    let SyntaxView::Ident {
        val, preresolved, ..
    } = ident.view()
    else {
        return Vec::new();
    };
    for pre in preresolved.iter() {
        if let PreresolvedView::Decl { n, fields } = pre.view() {
            if fields.is_nil() {
                if let Some(is_descr) = is_parser(env, n) {
                    return vec![ParserResolution::parser(n.clone(), is_descr)];
                }
            }
        }
    }
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(val);
    if is_parser_category(env, &erased) {
        return vec![ParserResolution::category(erased)];
    }
    let resolved: Vec<ParserResolution> = crate::env::resolve_name::resolve_global_name(
        env.clone(),
        opts,
        curr_ns.clone(),
        open_decls.clone(),
        val.clone(),
    )
    .iter()
    .filter_map(|p| {
        if p.snd().is_nil() {
            is_parser(env, p.fst()).map(|d| ParserResolution::parser(p.fst().clone(), d))
        } else {
            None
        }
    })
    .collect();
    if !resolved.is_empty() {
        return resolved;
    }
    use lean_types::lean::environment::EnvExtensionApi;
    let ext = crate::lean_globals::lean::parser::extension::ALIAS_EXTENSION.get();
    let inhabited = lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0));
    let aliases: Obj = crate::env::environment::get_state_unsafe(
        &inhabited,
        ext,
        env.clone(),
        ext.async_mode(),
        Name::anonymous(),
        false,
    );
    let found: LOption<Obj> =
        crate::data::data::name_map::basic::name_map_find_q(&aliases, &erased);
    match found.get() {
        // Another closure's alias is unknown here, as in a fresh process (spec 011 FR32).
        Some(a) if PARSER_ALIAS_TAGS.visible(env, &erased) => {
            vec![ParserResolution::alias(Value::from_obj(a.clone()))]
        }
        _ => Vec::new(),
    }
}

/// `ParserContext.resolveParserName ctx id unsetExporting`.
pub fn resolve_parser_name(
    ctx: &ParserContext,
    id: &Syntax,
    unset_exporting: bool,
) -> Vec<ParserResolution> {
    let m = module_ctx(ctx.to_parser_context_core());
    let env = if unset_exporting {
        crate::env::environment::set_exporting(m.env().clone(), false)
    } else {
        m.env().clone()
    };
    resolve_parser_name_core(&env, m.options(), m.curr_namespace(), m.open_decls(), id)
}

fn unexpected(s: ParserState, msg: &str) -> ParserState {
    super::types::mk_unexpected_error(s, LString::new(msg), List::nil(), true)
}

/// `parserOfStackFn offset`: the parser named by the identifier `offset` entries down the stack.
pub fn parser_of_stack_fn(offset: usize, ctx: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::parser::extension::{AliasValueView, ParserResolutionView};
    let size = super::types::state_stack_size(&s);
    if size < offset + 1 {
        return unexpected(
            s,
            "failed to determine parser using syntax stack, stack is too small",
        );
    }
    let parser_name = super::types::stack_get(s.stx_stack(), size - offset - 1);
    if !matches!(parser_name.view(), SyntaxView::Ident { .. }) {
        return unexpected(
            s,
            "failed to determine parser using syntax stack, the specified element on the stack is not an identifier",
        );
    }
    let ini_sz = super::types::state_stack_size(&s);
    let show = || {
        let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            parser_name.clone(),
            LOption::none(),
            false,
        );
        let w = slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get();
        slean_init::core_data::init::data::format::basic::pretty(f, w, Nat::small(0), Nat::small(0))
            .as_str()
            .to_owned()
    };
    let rs = resolve_parser_name(ctx, &parser_name, true);
    let s = match rs.as_slice() {
        [r] => match r.view() {
            ParserResolutionView::Category { cat } => b::category_parser_fn(cat, ctx, s),
            ParserResolutionView::Parser { decl, .. } => {
                let decl = decl.clone();
                let opts = module_ctx(ctx.to_parser_context_core()).options().clone();
                let prefer = !opt_bool(
                    &opts,
                    &b::name(&["internal", "parseQuotWithCurrentStage"]),
                    false,
                );
                super::types::with_reset_cache_fn(
                    |c, s| {
                        let core = c.to_parser_context_core().clone();
                        let m = module_ctx(&core).clone();
                        let o = crate::data::data::options::set_bool(
                            m.options().clone(),
                            b::name(&["interpreter", "prefer_native"]),
                            prefer,
                        );
                        let c2 = ParserContext::mk(
                            core.with_to_parser_module_context(m.with_options(o)),
                        );
                        eval_parser_const(decl, LOption::none(), c2, s)
                    },
                    ctx,
                    s,
                )
            }
            ParserResolutionView::Alias { p } => match p.view() {
                AliasValueView::Const { p } => super::types::run(&b::pfn(p), ctx, s),
                _ => {
                    return unexpected(
                        s,
                        &format!("parser alias {}, must not take parameters", show()),
                    );
                }
            },
        },
        [] => return unexpected(s, &format!("unknown parser {}", show())),
        _ => return unexpected(s, &format!("ambiguous parser name {}", show())),
    };
    if !super::types::has_error(&s) && super::types::state_stack_size(&s) != ini_sz + 1 {
        return unexpected(s, "expected parser to return exactly one syntax object");
    }
    s
}

/// `opt.get opts` at `Bool`: the option's Boolean value, else `def`.
fn opt_bool(opts: &lean_types::lean::data::options::Options, n: &Name, def: bool) -> bool {
    use lean_types::lean::data::kv_map::DataValueView;
    match crate::data::data::options::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// Port entries of part 2, with abi-gen's signatures.
pub mod ext_entries {
    use super::*;
    use lean_types::init::prelude::{TSyntax, TSyntaxApi};

    fn cl(o: &Obj) -> Closure {
        Closure::from_obj(o.clone())
    }

    fn list<T: Value>(v: Vec<T>) -> List<T> {
        v.into_iter()
            .rev()
            .fold(List::nil(), |acc, x| List::cons(x, acc))
    }

    /// `withOpenDeclFnCore`.
    #[lean_obj::lean_export("Lean.Parser.withOpenDeclFnCore")]
    pub fn with_open_decl_fn_core(
        stx: Syntax,
        p: Obj,
        c: ParserContext,
        s: ParserState,
    ) -> ParserState {
        super::with_open_decl_fn_core(&stx, &cl(&p), &c, s)
    }
    /// `withOpenFn`.
    #[lean_obj::lean_export("Lean.Parser.withOpenFn")]
    pub fn with_open_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
        super::with_open_fn(&cl(&p), &c, s)
    }
    /// `withOpenDeclFn`.
    #[lean_obj::lean_export("Lean.Parser.withOpenDeclFn")]
    pub fn with_open_decl_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
        super::with_open_decl_fn(&cl(&p), &c, s)
    }
    /// `withSetOptionFn`.
    #[lean_obj::lean_export("Lean.Parser.withSetOptionFn")]
    pub fn with_set_option_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
        super::with_set_option_fn(&cl(&p), &c, s)
    }
    /// `withSetOptionValueFn`.
    #[lean_obj::lean_export("Lean.Parser.withSetOptionValueFn")]
    pub fn with_set_option_value_fn(p: Obj, c: ParserContext, s: ParserState) -> ParserState {
        super::with_set_option_value_fn(&cl(&p), &c, s)
    }
    /// `ParserContext.resolveParserName`.
    #[lean_obj::lean_export("Lean.Parser.ParserContext.resolveParserName", boxed)]
    pub fn resolve_parser_name(
        c: ParserContext,
        id: TSyntax,
        unset_exporting: bool,
    ) -> List<ParserResolution> {
        list(super::resolve_parser_name(&c, id.raw(), unset_exporting))
    }
    /// `parserOfStackFn`.
    #[lean_obj::lean_export("Lean.Parser.parserOfStackFn", boxed)]
    pub fn parser_of_stack_fn(offset: &Nat, c: ParserContext, s: ParserState) -> ParserState {
        super::parser_of_stack_fn(offset.to_u64().unwrap_or(u64::MAX) as usize, &c, s)
    }
    /// `optionValueToDataValue?` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.optionValueToDataValue?",
        boxed
    )]
    pub fn option_value_to_data_value(val: &Syntax) -> LOption<DataValue> {
        match super::option_value_to_data_value(val) {
            Some(v) => LOption::some(v),
            None => LOption::none(),
        }
    }
    /// `withSetOptionValueFnCore` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.withSetOptionValueFnCore",
        boxed
    )]
    pub fn with_set_option_value_fn_core(
        n: Syntax,
        v: &Syntax,
        p: Obj,
        c: ParserContext,
        s: ParserState,
    ) -> ParserState {
        super::with_set_option_value_fn_core(&n, v, &cl(&p), &c, s)
    }
    /// `withNamespaces` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.withNamespaces", boxed)]
    pub fn with_namespaces(
        ids: lean_obj::LArray<Name>,
        add_open_simple: bool,
        p: Obj,
        c: ParserContext,
        s: ParserState,
    ) -> ParserState {
        let ids: Vec<Name> = ids.iter().cloned().collect();
        super::with_namespaces(&ids, add_open_simple, &cl(&p), &c, s)
    }
    /// `resolveParserNameCore` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.resolveParserNameCore",
        boxed
    )]
    pub fn resolve_parser_name_core(
        env: Env,
        opts: &lean_types::lean::data::options::Options,
        ns: Name,
        open_decls: List<OpenDecl>,
        id: TSyntax,
    ) -> List<ParserResolution> {
        list(super::resolve_parser_name_core(
            &env,
            opts,
            &ns,
            &open_decls,
            id.raw(),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// Part 3: input contexts, `runParserCategory` and `addParserCategory` (lines 356-500)

use lean_types::init::prelude::PosRaw;
use lean_types::lean::data::position::FileMapApi;

/// `String.crlfToLf text`: every `\r\n` becomes `\n`.
pub fn crlf_to_lf(text: &str) -> String {
    text.replace("\r\n", "\n")
}

/// The last input string [`file_map_of_string`] mapped, and its map (the string kept alive so its
/// address names it alone).
const LAST_FILE_MAP: crate::session::Field<
    std::cell::RefCell<Option<(LString, lean_types::lean::data::position::FileMap)>>,
> = crate::session::Field(|s| &s.parser_extension.last_file_map);

/// The parser's part of this thread's elaboration session ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    last_file_map: std::cell::RefCell<Option<(LString, lean_types::lean::data::position::FileMap)>>,
}

impl Session {
    pub(crate) fn reset(&self) {
        crate::session::clear(&self.last_file_map);
    }
}

/// `FileMap.ofString input`, reused while the same string object comes back.
fn file_map_of_string(input: &LString) -> lean_types::lean::data::position::FileMap {
    let addr = |s: &LString| lean_obj::ffi::as_raw(s.as_obj()) as usize;
    let kept = LAST_FILE_MAP.with(|c| {
        c.borrow()
            .as_ref()
            .filter(|(s, _)| addr(s) == addr(input))
            .map(|(_, m)| m.clone())
    });
    if let Some(m) = kept {
        return m;
    }
    let m = crate::data::data::position::of_string(input.clone());
    let old = LAST_FILE_MAP.with(|c| c.borrow_mut().replace((input.clone(), m.clone())));
    // the replaced string and map are released outside the borrow
    drop(old);
    m
}

/// `mkInputContext input fileName normalizeLineEndings endPos`.
///
/// `FileMap.ofString` is computed once per input string object: docstring elaboration (Verso
/// roles, `parseContent`) builds an input context over the whole file's source for each code
/// element, and rebuilding its map each time made such files quadratic. And when the input has no
/// `\r\n`, `crlfToLf` gives the same contents, so the normalized map is the first one.
pub fn mk_input_context(
    input: &LString,
    file_name: &LString,
    normalize: bool,
    end_pos: &PosRaw,
) -> InputContext {
    let text = file_map_of_string(input);
    let (text, end) = if normalize {
        let end_pos2 = crate::data::data::position::to_position(text.clone(), end_pos);
        let text = if text.source().as_str().contains("\r\n") {
            crate::data::data::position::of_string(LString::new(&crlf_to_lf(
                text.source().as_str(),
            )))
        } else {
            text
        };
        let end = crate::data::data::position::of_position(&text, end_pos2);
        (text, end)
    } else {
        (text, end_pos.clone())
    };
    let source = text.source().clone();
    let raw_end = super::types::pos(source.as_str().len());
    if super::types::pos_usize(&end) <= source.as_str().len() {
        InputContext::mk(source, file_name.clone(), text, end)
    } else {
        InputContext::mk(source, file_name.clone(), text, raw_end)
    }
}

/// `runParserCategory env catName input fileName`.
pub fn run_parser_category(
    env: &LeanEnvironment,
    cat_name: &Name,
    input: &LString,
    file_name: &LString,
) -> Except<LString, Syntax> {
    let ictx = mk_input_context(
        input,
        file_name,
        true,
        &super::types::pos(input.as_str().len()),
    );
    let pmctx = ParserModuleContext::mk(
        env.clone(),
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        Name::anonymous(),
        List::nil(),
    );
    let cc = CacheableParserContext::mk(
        Nat::small(0),
        Nat::small(0),
        false,
        LOption::none(),
        lean_obj::LArray::new(),
    );
    let c = ParserContext::mk(ParserContextCore::mk(
        ictx.clone(),
        pmctx,
        cc,
        get_token_table(env),
    ));
    let s = mk_parser_state(input);
    let s = b::whitespace(&c, s);
    let s = if super::types::has_error(&s) {
        s
    } else {
        category_parser_fn_impl(cat_name, &c, s)
    };
    if !super::types::all_errors(&s).is_empty() {
        Except::error(super::types::to_error_msg(&ictx, &s))
    } else if super::types::input_at_end(&ictx, super::types::state_pos(&s)) {
        Except::ok(super::types::stack_back(s.stx_stack()))
    } else {
        let s = super::types::mk_error(s, "end of input");
        Except::error(super::types::to_error_msg(&ictx, &s))
    }
}

/// `addParserCategory env catName declName behavior`.
pub fn add_parser_category(
    env: LeanEnvironment,
    cat_name: &Name,
    decl_name: &Name,
    behavior: LeadingIdentBehavior,
) -> Except<LString, LeanEnvironment> {
    use lean_types::lean::parser::extension::EntryApi;
    if is_parser_category(&env, cat_name) {
        return error(category_already_defined(cat_name));
    }
    let ext = crate::lean_globals::lean::parser::extension::PARSER_EXTENSION
        .get()
        .clone();
    let entry = Entry::category(cat_name.clone(), decl_name.clone(), behavior);
    Except::ok(crate::env::scoped_env_extension::add_entry(ext, env, entry))
}

/// Port entries of part 3, with abi-gen's signatures.
pub mod ext_entries3 {
    use super::*;

    /// `mkInputContext` (its proof argument is erased by the export glue).
    #[lean_obj::lean_export("Lean.Parser.mkInputContext", erased = [4], boxed, red_arg(x0, x1, x2, x3), red_arg_boxed)]
    pub fn mk_input_context(
        input: LString,
        file_name: LString,
        normalize: bool,
        end_pos: PosRaw,
    ) -> InputContext {
        super::mk_input_context(&input, &file_name, normalize, &end_pos)
    }
    /// `runParserCategory`.
    #[lean_obj::lean_export("Lean.Parser.runParserCategory")]
    pub fn run_parser_category(
        env: LeanEnvironment,
        cat_name: Name,
        input: LString,
        file_name: LString,
    ) -> Except<LString, Syntax> {
        super::run_parser_category(&env, &cat_name, &input, &file_name)
    }
    /// `addParserCategory`.
    #[lean_obj::lean_export("Lean.Parser.addParserCategory", boxed, repr(x3 = u8))]
    pub fn add_parser_category(
        env: LeanEnvironment,
        cat_name: Name,
        decl_name: Name,
        behavior: LeadingIdentBehavior,
    ) -> Except<LString, LeanEnvironment> {
        super::add_parser_category(env, &cat_name, &decl_name, behavior)
    }
}

/// Port entries of `Lean.Parser.Extension`'s category and token-table helpers, with abi-gen's
/// signatures.
pub mod ext_entries4 {
    use super::*;

    /// `throwParserCategoryAlreadyDefined` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.throwParserCategoryAlreadyDefined", erased = [0], red_arg(x1))]
    pub fn throw_parser_category_already_defined(cat_name: Name) -> Obj {
        error::<Obj>(category_already_defined(&cat_name)).into_obj()
    }
    /// `throwUnknownParserCategory`.
    #[lean_obj::lean_export("Lean.Parser.throwUnknownParserCategory", erased = [0], red_arg(x1))]
    pub fn throw_unknown_parser_category(cat_name: Name) -> Obj {
        error::<Obj>(unknown_category(&cat_name)).into_obj()
    }
    /// `addParserCategoryCore` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.addParserCategoryCore")]
    pub fn add_parser_category_core(
        categories: ParserCategories,
        cat_name: Name,
        initial: ParserCategory,
    ) -> Except<LString, ParserCategories> {
        super::add_parser_category_core(categories, cat_name, initial)
    }
    /// `addTokenConfig` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.addTokenConfig")]
    pub fn add_token_config(tokens: Trie<LString>, tk: LString) -> Except<LString, Trie<LString>> {
        super::add_token_config(tokens, &tk)
    }
    /// `addTrailingParserAux` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.addTrailingParserAux")]
    pub fn add_trailing_parser_aux(
        tables: PrattParsingTables,
        p: Parser,
        prio: Nat,
    ) -> PrattParsingTables {
        super::add_trailing_parser_aux(tables, &p, &prio)
    }
}

// ---------------------------------------------------------------------------------------------
// The builtin node kinds and the parser alias registries (Extension.lean: registerBuiltinNodeKind,
// registerAliasCore … ensureConstantParserAlias, registerParserAttributeHook), over the builtin
// `IO.Ref`s through lean-obj's `LeanRef`.

type IoError = lean_types::init::system::io_error::Error;
type IoResult<T> = Result<T, IoError>;
type NameMap<V> = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, V>;

fn user_error(s: String) -> IoError {
    slean_init::system::init::system::io_error::user_error(LString::new(&s))
}

fn name_cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// The builtin reference `r`, viewed as holding `T`.
fn builtin_ref<T: Value>(r: &Obj) -> IoResult<lean_obj::monad::LeanRef<T>> {
    lean_obj::monad::LeanRef::new(r.clone()).ok_or_else(|| user_error("not an IO.Ref".to_string()))
}

/// `registerBuiltinNodeKind k`.
pub fn register_builtin_node_kind(k: Name) -> IoResult<()> {
    let r: lean_obj::monad::LeanRef<SyntaxNodeKindSet> = builtin_ref(
        crate::lean_globals::lean::parser::extension::BUILTIN_SYNTAX_NODE_KIND_SET_REF.get(),
    )?;
    r.modify(|s| s.insert(k, Obj::boxed(0)));
    Ok(())
}

mod alias_imports {
    lean_obj::import! {
        /// `Lean.initializing`.
        pub fn lean_initializing() -> bool = "l_Lean_initializing";
    }
}

/// `registerAliasCore mapRef aliasName value`: only while initializing, once per name.
pub fn register_alias_core(map_ref: &Obj, alias_name: Name, value: Obj) -> IoResult<()> {
    use slean_rt::containers::TreeMapExt;
    // `Lean.initializing` (Lean/ImportingFlag.lean): `IO.initializing <||> importingRef.get`, true
    // while builtin initializers run and while imported modules' `initialize`s run (spec 023 FR66)
    if !alias_imports::lean_initializing() {
        return Err(user_error(
            "aliases can only be registered during initialization".to_string(),
        ));
    }
    let r: lean_obj::monad::LeanRef<NameMap<Obj>> = builtin_ref(map_ref)?;
    if r.get().contains(name_cmp, &alias_name) {
        return Err(user_error(format!(
            "alias `{}` has already been declared",
            name_to_string(&alias_name)
        )));
    }
    r.modify(|m| m.insert(name_cmp, alias_name, value));
    Ok(())
}

/// `getAlias mapRef aliasName`.
pub fn get_alias(map_ref: &Obj, alias_name: &Name) -> IoResult<Option<Obj>> {
    use slean_rt::containers::TreeMapExt;
    let r: lean_obj::monad::LeanRef<NameMap<Obj>> = builtin_ref(map_ref)?;
    Ok(r.get().get(name_cmp, alias_name).cloned())
}

/// The `AliasValue` constructor of `v` (`const` 0, `unary` 1, `binary` 2) and its field.
fn alias_value(v: &Obj) -> (u8, Obj) {
    match v.ctor() {
        Some(c) => (c.tag(), c.field(0).clone()),
        None => (0, Obj::boxed(0)),
    }
}

/// `AliasTable.getConst aliases aliasName`.
pub fn alias_table_get_const(aliases: &NameMap<Obj>, alias_name: &Name) -> Result<Obj, String> {
    use slean_rt::containers::TreeMapExt;
    let s = name_to_string(alias_name);
    match aliases.get(name_cmp, alias_name).map(alias_value) {
        Some((0, p)) => Ok(p),
        Some((1, _)) => Err(format!(
            "parser `{s}` is not a constant, it takes one argument"
        )),
        Some(_) => Err(format!(
            "parser `{s}` is not a constant, it takes two arguments"
        )),
        None => Err(format!("parser `{s}` was not found")),
    }
}

/// `AliasTable.getUnary aliases aliasName`.
pub fn alias_table_get_unary(aliases: &NameMap<Obj>, alias_name: &Name) -> Result<Obj, String> {
    use slean_rt::containers::TreeMapExt;
    let s = name_to_string(alias_name);
    match aliases.get(name_cmp, alias_name).map(alias_value) {
        Some((1, p)) => Ok(p),
        Some(_) => Err(format!("parser `{s}` does not take one argument")),
        None => Err(format!("parser `{s}` was not found")),
    }
}

/// `AliasTable.getBinary aliases aliasName`.
pub fn alias_table_get_binary(aliases: &NameMap<Obj>, alias_name: &Name) -> Result<Obj, String> {
    use slean_rt::containers::TreeMapExt;
    let s = name_to_string(alias_name);
    match aliases.get(name_cmp, alias_name).map(alias_value) {
        Some((2, p)) => Ok(p),
        Some(_) => Err(format!("parser `{s}` does not take two arguments")),
        None => Err(format!("parser `{s}` was not found")),
    }
}

/// The alias table `mapRef` holds.
fn alias_table(map_ref: &Obj) -> IoResult<NameMap<Obj>> {
    let r: lean_obj::monad::LeanRef<NameMap<Obj>> = builtin_ref(map_ref)?;
    Ok(r.get())
}

/// `AliasTable.getConst`'s `Except String` as `IO`'s error (`IO.ofExcept`).
fn io_of_string(r: Result<Obj, String>) -> IoResult<Obj> {
    r.map_err(user_error)
}

/// `getConstAlias mapRef aliasName`.
pub fn get_const_alias(map_ref: &Obj, alias_name: Name) -> IoResult<Obj> {
    io_of_string(alias_table_get_const(&alias_table(map_ref)?, &alias_name))
}

/// `getUnaryAlias mapRef aliasName`.
pub fn get_unary_alias(map_ref: &Obj, alias_name: Name) -> IoResult<Obj> {
    io_of_string(alias_table_get_unary(&alias_table(map_ref)?, &alias_name))
}

/// `getBinaryAlias mapRef aliasName`.
pub fn get_binary_alias(map_ref: &Obj, alias_name: Name) -> IoResult<Obj> {
    io_of_string(alias_table_get_binary(&alias_table(map_ref)?, &alias_name))
}

/// `{ : ParserAliasInfo }`: `declName := .anonymous`, `stackSz? := some 1`, `autoGroupArgs := true`.
fn default_alias_info() -> lean_types::lean::parser::extension::ParserAliasInfo {
    use lean_types::lean::parser::extension::{ParserAliasInfo, ParserAliasInfoApi};
    ParserAliasInfo::mk(Name::anonymous(), LOption::some(Nat::small(1)), true)
}

/// `getParserAliasInfo aliasName`.
pub fn get_parser_alias_info(
    alias_name: &Name,
) -> IoResult<lean_types::lean::parser::extension::ParserAliasInfo> {
    use slean_rt::containers::TreeMapExt;
    let r: lean_obj::monad::LeanRef<NameMap<lean_types::lean::parser::extension::ParserAliasInfo>> =
        builtin_ref(crate::lean_globals::lean::parser::extension::PARSER_ALIASES2INFO_REF.get())?;
    Ok(r.get()
        .get(name_cmp, alias_name)
        .cloned()
        .unwrap_or_else(default_alias_info))
}

// spec 011 FR32: the module whose initializers registered each parser alias (`registerAlias`), so
// that an environment resolves only its imports' aliases.
static PARSER_ALIAS_TAGS: crate::env::environment::KeyedTags =
    crate::env::environment::KeyedTags::new();

/// `registerAlias aliasName declName p kind? info`, tagged with the module whose initializers
/// register it (spec 011 FR32).
pub fn register_alias(
    alias_name: Name,
    decl_name: Name,
    p: Obj,
    kind: LOption<Name>,
    info: lean_types::lean::parser::extension::ParserAliasInfo,
) -> IoResult<()> {
    use lean_types::lean::parser::extension::ParserAliasInfoApi;
    use slean_rt::containers::TreeMapExt;
    register_alias_core(
        crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get(),
        alias_name.clone(),
        p,
    )?;
    PARSER_ALIAS_TAGS.note(&alias_name);
    if let Some(k) = kind.get() {
        let r: lean_obj::monad::LeanRef<NameMap<Name>> =
            builtin_ref(crate::lean_globals::lean::parser::extension::PARSER_ALIAS2KIND_REF.get())?;
        let k = k.clone();
        let a = alias_name.clone();
        r.modify(|m| m.insert(name_cmp, a, k));
    }
    let r: lean_obj::monad::LeanRef<NameMap<lean_types::lean::parser::extension::ParserAliasInfo>> =
        builtin_ref(crate::lean_globals::lean::parser::extension::PARSER_ALIASES2INFO_REF.get())?;
    let info = info.with_decl_name(decl_name);
    r.modify(|m| m.insert(name_cmp, alias_name, info));
    Ok(())
}

/// `isParserAlias aliasName`.
pub fn is_parser_alias(alias_name: &Name) -> IoResult<bool> {
    Ok(get_alias(
        crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get(),
        alias_name,
    )?
    .is_some())
}

/// `getSyntaxKindOfParserAlias? aliasName`.
pub fn get_syntax_kind_of_parser_alias_q(alias_name: &Name) -> IoResult<LOption<Name>> {
    use slean_rt::containers::TreeMapExt;
    let r: lean_obj::monad::LeanRef<NameMap<Name>> =
        builtin_ref(crate::lean_globals::lean::parser::extension::PARSER_ALIAS2KIND_REF.get())?;
    Ok(match r.get().get(name_cmp, alias_name) {
        Some(k) => LOption::some(k.clone()),
        None => LOption::none(),
    })
}

/// `registerParserAttributeHook hook`.
pub fn register_parser_attribute_hook(hook: Obj) -> IoResult<()> {
    let r: lean_obj::monad::LeanRef<List<Obj>> =
        builtin_ref(crate::lean_globals::lean::parser::extension::PARSER_ATTRIBUTE_HOOKS.get())?;
    r.modify(|hooks| {
        use lean_types::ListApi;
        List::cons(hook, hooks)
    });
    Ok(())
}

/// Port entries of the alias registries.
pub mod alias_entries {
    use super::*;

    /// `registerBuiltinNodeKind`.
    #[lean_obj::lean_export("Lean.Parser.registerBuiltinNodeKind", io, boxed)]
    pub fn register_builtin_node_kind(k: Name) -> IoResult<()> {
        super::register_builtin_node_kind(k)
    }
    /// `registerAliasCore`.
    #[lean_obj::lean_export("Lean.Parser.registerAliasCore", erased = [0], io, boxed, red_arg(x1 borrowed, x2, x3, void), red_arg_boxed)]
    pub fn register_alias_core(
        map_ref: &Obj,
        alias_name: Name,
        value: lean_types::lean::parser::extension::AliasValue<Obj>,
    ) -> IoResult<()> {
        super::register_alias_core(map_ref, alias_name, value.into_obj())
    }
    /// `getAlias`.
    #[lean_obj::lean_export("Lean.Parser.getAlias", erased = [0], io, boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn get_alias(
        map_ref: &Obj,
        alias_name: &Name,
    ) -> IoResult<LOption<lean_types::lean::parser::extension::AliasValue<Obj>>> {
        Ok(match super::get_alias(map_ref, alias_name)? {
            Some(v) => LOption::some(lean_types::lean::parser::extension::AliasValue::from_obj(v)),
            None => LOption::none(),
        })
    }
    /// `getConstAlias`.
    #[lean_obj::lean_export("Lean.Parser.getConstAlias", erased = [0], io, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed)]
    pub fn get_const_alias(map_ref: &Obj, alias_name: Name) -> IoResult<Obj> {
        super::get_const_alias(map_ref, alias_name)
    }
    /// `getUnaryAlias`.
    #[lean_obj::lean_export("Lean.Parser.getUnaryAlias", erased = [0], io, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed)]
    pub fn get_unary_alias(map_ref: &Obj, alias_name: Name) -> IoResult<Obj> {
        super::get_unary_alias(map_ref, alias_name)
    }
    /// `getBinaryAlias`.
    #[lean_obj::lean_export("Lean.Parser.getBinaryAlias", erased = [0], io, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed)]
    pub fn get_binary_alias(map_ref: &Obj, alias_name: Name) -> IoResult<Obj> {
        super::get_binary_alias(map_ref, alias_name)
    }
    /// `AliasTable.getConst`.
    #[lean_obj::lean_export("Lean.Parser.AliasTable.getConst", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
    pub fn alias_table_get_const(aliases: &Obj, alias_name: Name) -> Except<LString, Obj> {
        except_of(super::alias_table_get_const(
            NameMap::cast_ref(aliases),
            &alias_name,
        ))
    }
    /// `AliasTable.getUnary`.
    #[lean_obj::lean_export("Lean.Parser.AliasTable.getUnary", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
    pub fn alias_table_get_unary(aliases: &Obj, alias_name: Name) -> Except<LString, Obj> {
        except_of(super::alias_table_get_unary(
            NameMap::cast_ref(aliases),
            &alias_name,
        ))
    }
    /// `AliasTable.getBinary`.
    #[lean_obj::lean_export("Lean.Parser.AliasTable.getBinary", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
    pub fn alias_table_get_binary(aliases: &Obj, alias_name: Name) -> Except<LString, Obj> {
        except_of(super::alias_table_get_binary(
            NameMap::cast_ref(aliases),
            &alias_name,
        ))
    }
    /// `getParserAliasInfo`.
    #[lean_obj::lean_export("Lean.Parser.getParserAliasInfo", io, boxed)]
    pub fn get_parser_alias_info(
        alias_name: &Name,
    ) -> IoResult<lean_types::lean::parser::extension::ParserAliasInfo> {
        super::get_parser_alias_info(alias_name)
    }
    /// `registerAlias`.
    #[lean_obj::lean_export("Lean.Parser.registerAlias", io, boxed)]
    pub fn register_alias(
        alias_name: Name,
        decl_name: Name,
        p: lean_types::lean::parser::extension::AliasValue<Parser>,
        kind: LOption<Name>,
        info: lean_types::lean::parser::extension::ParserAliasInfo,
    ) -> IoResult<()> {
        super::register_alias(alias_name, decl_name, p.into_obj(), kind, info)
    }
    /// `isParserAlias`.
    #[lean_obj::lean_export("Lean.Parser.isParserAlias", io, boxed)]
    pub fn is_parser_alias(alias_name: &Name) -> IoResult<bool> {
        super::is_parser_alias(alias_name)
    }
    /// `getSyntaxKindOfParserAlias?`.
    #[lean_obj::lean_export("Lean.Parser.getSyntaxKindOfParserAlias?", io, boxed)]
    pub fn get_syntax_kind_of_parser_alias_q(alias_name: &Name) -> IoResult<LOption<Name>> {
        super::get_syntax_kind_of_parser_alias_q(alias_name)
    }
    /// `ensureUnaryParserAlias`.
    #[lean_obj::lean_export("Lean.Parser.ensureUnaryParserAlias", io, boxed)]
    pub fn ensure_unary_parser_alias(alias_name: Name) -> IoResult<()> {
        super::get_unary_alias(
            crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get(),
            alias_name,
        )
        .map(|_| ())
    }
    /// `ensureBinaryParserAlias`.
    #[lean_obj::lean_export("Lean.Parser.ensureBinaryParserAlias", io, boxed)]
    pub fn ensure_binary_parser_alias(alias_name: Name) -> IoResult<()> {
        super::get_binary_alias(
            crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get(),
            alias_name,
        )
        .map(|_| ())
    }
    /// `ensureConstantParserAlias`.
    #[lean_obj::lean_export("Lean.Parser.ensureConstantParserAlias", io, boxed)]
    pub fn ensure_constant_parser_alias(alias_name: Name) -> IoResult<()> {
        super::get_const_alias(
            crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get(),
            alias_name,
        )
        .map(|_| ())
    }
    /// `registerParserAttributeHook`.
    #[lean_obj::lean_export("Lean.Parser.registerParserAttributeHook", io, boxed)]
    pub fn register_parser_attribute_hook(
        hook: lean_types::lean::parser::extension::ParserAttributeHook,
    ) -> IoResult<()> {
        super::register_parser_attribute_hook(hook.into_obj())
    }
}

// ---------------------------------------------------------------------------------------------
// The builtin parser tables (Extension.lean: addBuiltinParserCategory, ParserExtension.mkInitial,
// updateBuiltinTokens, addBuiltinParser, addBuiltinLeadingParser, addBuiltinTrailingParser,
// runParserAttributeHooks)

/// `IO.ofExcept` at `Except String`: the error as `IO.userError`.
fn io_of_except<T: Value>(e: Except<LString, T>) -> IoResult<T> {
    use lean_types::init::prelude::ExceptView;
    match e.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(user_error(a0.as_str().to_string())),
    }
}

/// `addBuiltinParserCategory catName declName behavior` (private).
pub fn add_builtin_parser_category(
    cat_name: Name,
    decl_name: Name,
    behavior: lean_types::lean::parser::basic::LeadingIdentBehavior,
) -> IoResult<()> {
    let r: lean_obj::monad::LeanRef<ParserCategories> = builtin_ref(
        crate::lean_globals::lean::parser::extension::BUILTIN_PARSER_CATEGORIES_REF.get(),
    )?;
    let categories = r.get();
    let cat = ParserCategory::mk(
        decl_name,
        PersistentHashMapExt::empty(),
        empty_tables(),
        behavior,
    );
    let categories = io_of_except(add_parser_category_core(categories, cat_name, cat))?;
    r.set(categories);
    Ok(())
}

/// `ParserExtension.mkInitial` (private): the builtin tokens, kinds and categories.
pub fn parser_extension_mk_initial() -> IoResult<State> {
    use lean_types::lean::parser::extension::StateApi;
    let tokens: lean_obj::monad::LeanRef<Trie<LString>> =
        builtin_ref(crate::lean_globals::lean::parser::extension::BUILTIN_TOKEN_TABLE.get())?;
    let kinds: lean_obj::monad::LeanRef<SyntaxNodeKindSet> = builtin_ref(
        crate::lean_globals::lean::parser::extension::BUILTIN_SYNTAX_NODE_KIND_SET_REF.get(),
    )?;
    let categories: lean_obj::monad::LeanRef<ParserCategories> = builtin_ref(
        crate::lean_globals::lean::parser::extension::BUILTIN_PARSER_CATEGORIES_REF.get(),
    )?;
    // On import, this runs after the imported modules' initializers, which may register aliases.
    let aliases: lean_obj::monad::LeanRef<Obj> =
        builtin_ref(crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get())?;
    Ok(State::mk(
        tokens.get(),
        kinds.get(),
        categories.get(),
        aliases.get(),
    ))
}

/// spec 011 FR31: the parser extension's state `s` with the alias table as it is now, as
/// `ParserExtension.mkInitial` reads it after an import's initializers: a continued import's later
/// modules' initializers may have registered aliases since its base's state was made.
pub fn with_current_aliases(s: Obj) -> Obj {
    use lean_types::lean::parser::extension::StateApi;
    match builtin_ref::<Obj>(crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get())
    {
        Ok(aliases) => State::from_obj(s).with_aliases(aliases.get()).into_obj(),
        Err(_) => s,
    }
}

/// `updateBuiltinTokens info declName` (private): the parser's tokens added to the builtin token
/// table (left empty when one is invalid, as `swap {}` leaves it).
pub fn update_builtin_tokens(info: &ParserInfo, decl_name: &Name) -> IoResult<()> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::data::trie::TrieApi;
    let r: lean_obj::monad::LeanRef<Trie<LString>> =
        builtin_ref(crate::lean_globals::lean::parser::extension::BUILTIN_TOKEN_TABLE.get())?;
    // `builtinTokenTable.swap {}`
    let mut taken = None;
    r.modify(|t| {
        taken = Some(t);
        Trie::leaf(LOption::none())
    });
    let table = taken.unwrap_or_else(|| Trie::leaf(LOption::none()));
    match add_parser_tokens(table, info).view() {
        ExceptView::Ok { a0 } => {
            r.set(a0.clone());
            Ok(())
        }
        ExceptView::Error { a0 } => Err(user_error(format!(
            "invalid builtin parser `{}`, {}",
            name_to_string(&crate::core::private_name::private_to_user_name(
                decl_name.clone()
            )),
            a0.as_str()
        ))),
    }
}

/// `addBuiltinParser catName declName leading p prio`.
pub fn add_builtin_parser(
    cat_name: Name,
    decl_name: Name,
    leading: bool,
    p: Parser,
    prio: Nat,
) -> IoResult<()> {
    use lean_types::lean::parser::types::{ParserApi, ParserInfoApi};
    let p = crate::parser::safe::extension::eval_inside_quot(decl_name.clone(), p);
    let r: lean_obj::monad::LeanRef<ParserCategories> = builtin_ref(
        crate::lean_globals::lean::parser::extension::BUILTIN_PARSER_CATEGORIES_REF.get(),
    )?;
    let categories = r.get();
    let categories = io_of_except(add_parser(
        categories, &cat_name, &decl_name, leading, &p, &prio,
    ))?;
    r.set(categories);
    let kinds: lean_obj::monad::LeanRef<SyntaxNodeKindSet> = builtin_ref(
        crate::lean_globals::lean::parser::extension::BUILTIN_SYNTAX_NODE_KIND_SET_REF.get(),
    )?;
    let collect = lean_obj::closure::Closure::from_obj(p.info().collect_kinds().clone());
    kinds.modify(|s| SyntaxNodeKindSet::from_obj(collect.apply1(s.into_obj())));
    update_builtin_tokens(p.info(), &decl_name)
}

/// `runParserAttributeHooks catName declName builtin`: each registered hook's `postAdd`.
pub fn run_parser_attribute_hooks(
    m: &mut lean_types::monad::CoreM<'_>,
    cat_name: Name,
    decl_name: Name,
    builtin: bool,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::parser::extension::{ParserAttributeHook, ParserAttributeHookApi};
    let hooks: List<Obj> = match lean_obj::monad::LeanRef::<List<Obj>>::new(
        crate::lean_globals::lean::parser::extension::PARSER_ATTRIBUTE_HOOKS
            .get()
            .clone(),
    ) {
        Some(r) => r.get(),
        None => List::nil(),
    };
    for hook in hooks.iter() {
        let post_add = ParserAttributeHook::from_obj(hook.clone())
            .post_add()
            .clone();
        lean_obj::closure::Closure::from_obj(post_add)
            .call(
                m,
                vec![
                    cat_name.clone().into_obj(),
                    decl_name.clone().into_obj(),
                    Obj::boxed(builtin as usize),
                ],
            )
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
    }
    Ok(())
}

/// Port entries of the builtin parser tables.
pub mod builtin_entries {
    use super::*;

    /// `addBuiltinParserCategory` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.addBuiltinParserCategory", io, boxed, repr(x2 = u8))]
    pub fn add_builtin_parser_category(
        cat_name: Name,
        decl_name: Name,
        behavior: lean_types::lean::parser::basic::LeadingIdentBehavior,
    ) -> IoResult<()> {
        super::add_builtin_parser_category(cat_name, decl_name, behavior)
    }
    /// `ParserExtension.mkInitial` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.ParserExtension.mkInitial",
        io,
        boxed
    )]
    pub fn parser_extension_mk_initial() -> IoResult<State> {
        super::parser_extension_mk_initial()
    }
    /// `updateBuiltinTokens` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.updateBuiltinTokens",
        io,
        boxed
    )]
    pub fn update_builtin_tokens(info: ParserInfo, decl_name: Name) -> IoResult<()> {
        super::update_builtin_tokens(&info, &decl_name)
    }
    /// `addBuiltinParser`.
    #[lean_obj::lean_export("Lean.Parser.addBuiltinParser", io, boxed)]
    pub fn add_builtin_parser(
        cat_name: Name,
        decl_name: Name,
        leading: bool,
        p: Parser,
        prio: Nat,
    ) -> IoResult<()> {
        super::add_builtin_parser(cat_name, decl_name, leading, p, prio)
    }
    /// `addBuiltinLeadingParser`.
    #[lean_obj::lean_export("Lean.Parser.addBuiltinLeadingParser", io, boxed)]
    pub fn add_builtin_leading_parser(
        cat_name: Name,
        decl_name: Name,
        p: Parser,
        prio: Nat,
    ) -> IoResult<()> {
        super::add_builtin_parser(cat_name, decl_name, true, p, prio)
    }
    /// `addBuiltinTrailingParser`.
    #[lean_obj::lean_export("Lean.Parser.addBuiltinTrailingParser", io, boxed)]
    pub fn add_builtin_trailing_parser(
        cat_name: Name,
        decl_name: Name,
        p: Parser,
        prio: Nat,
    ) -> IoResult<()> {
        super::add_builtin_parser(cat_name, decl_name, false, p, prio)
    }
    /// `runParserAttributeHooks`.
    #[lean_obj::lean_export("Lean.Parser.runParserAttributeHooks", boxed)]
    pub fn run_parser_attribute_hooks(
        m: &mut lean_types::monad::CoreM<'_>,
        cat_name: Name,
        decl_name: Name,
        builtin: bool,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        super::run_parser_attribute_hooks(m, cat_name, decl_name, builtin)
    }
}

// ---------------------------------------------------------------------------------------------
// Entries, kinds and the context-adapting parsers (Extension.lean: Entry.toOLeanEntry,
// getCategory, isValidSyntaxNodeKind, commandParser, withOpen, withOpenDecl, withSetOption,
// withSetOptionValue, parserOfStack)

mod wrap_imports {
    lean_obj::import! {
        pub pap fn with_open_fn_pap(p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withOpenFn" / 3;
        pub pap fn with_open_decl_fn_pap(p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withOpenDeclFn" / 3;
        pub pap fn with_set_option_fn_pap(p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withSetOptionFn" / 3;
        pub pap fn with_set_option_value_fn_pap(p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withSetOptionValueFn" / 3;
        /// `fun c => { c with prec }`, as compiled.
        pub pap fn parser_of_stack_lam_0_pap(prec: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_parserOfStack___lam__0" / 2;
        pub pap fn parser_of_stack_fn_pap(offset: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_parserOfStackFn___boxed" / 3;
    }
}

/// `Entry.toOLeanEntry e`.
pub fn entry_to_olean_entry(e: &Entry) -> lean_types::lean::parser::extension::OLeanEntry {
    use lean_types::lean::parser::extension::{OLeanEntry, OLeanEntryApi};
    match e.view() {
        EntryView::Token { val } => OLeanEntry::token(val.clone()),
        EntryView::Kind { val } => OLeanEntry::kind(val.clone()),
        EntryView::Category {
            cat_name,
            decl_name,
            behavior,
        } => OLeanEntry::category(cat_name.clone(), decl_name.clone(), behavior),
        EntryView::Parser {
            cat_name,
            decl_name,
            prio,
            leading,
            p,
            ..
        } => {
            // Whether the parser is leading and its first tokens, so that importing can add it to
            // the parsing tables without evaluating it.
            use lean_types::lean::parser::types::{ParserApi as _, ParserInfoApi as _};
            OLeanEntry::parser(
                cat_name.clone(),
                decl_name.clone(),
                leading,
                p.info().first_tokens().clone(),
                prio.clone(),
            )
        }
        EntryView::_Phantom(never, _) => match never {},
    }
}

/// `isValidSyntaxNodeKind env k`: a registered kind, or (in stage 0) any constant.
pub fn is_valid_syntax_node_kind(env: &LeanEnvironment, k: &Name) -> bool {
    ext_state(env).kinds().contains(k)
        || (is_stage0() && crate::env::environment::contains(env.clone(), k.clone(), true))
}

/// `commandParser rbp`: `categoryParser `command rbp`.
pub fn command_parser(rbp: Nat) -> Parser {
    crate::parser::safe::entries::category_parser(b::name(&["command"]), rbp)
}

fn wrap_fn(p: Parser, f: impl FnOnce(Obj) -> lean_obj::closure::Closure) -> Parser {
    use lean_types::lean::parser::types::ParserApi as _;
    let info = p.info().clone();
    let pf = p.r#fn().clone();
    Parser::mk(info, f(pf).into_obj())
}

/// `withOpen p`.
pub fn with_open(p: Parser) -> Parser {
    wrap_fn(p, wrap_imports::with_open_fn_pap)
}

/// `withOpenDecl p`.
pub fn with_open_decl(p: Parser) -> Parser {
    wrap_fn(p, wrap_imports::with_open_decl_fn_pap)
}

/// `withSetOption p`.
pub fn with_set_option(p: Parser) -> Parser {
    wrap_fn(p, wrap_imports::with_set_option_fn_pap)
}

/// `withSetOptionValue p`.
pub fn with_set_option_value(p: Parser) -> Parser {
    wrap_fn(p, wrap_imports::with_set_option_value_fn_pap)
}

/// `parserOfStack offset prec`: `parserOfStackFn offset` under the precedence `prec`.
pub fn parser_of_stack(offset: Nat, prec: Nat) -> Parser {
    let adapt = wrap_imports::parser_of_stack_lam_0_pap(prec.into_obj());
    let f = wrap_imports::parser_of_stack_fn_pap(offset.into_obj());
    b::parser_of(super::imports::adapt_cacheable_context_fn_pap(
        adapt.into_obj(),
        f.into_obj(),
    ))
}

/// Port entries of the entries, kinds and context-adapting parsers.
pub mod wrap_entries {
    use super::*;

    /// `ParserExtension.Entry.toOLeanEntry`.
    #[lean_obj::lean_export("Lean.Parser.ParserExtension.Entry.toOLeanEntry")]
    pub fn entry_to_olean_entry(e: Entry) -> lean_types::lean::parser::extension::OLeanEntry {
        super::entry_to_olean_entry(&e)
    }
    /// `getCategory`.
    #[lean_obj::lean_export("Lean.Parser.getCategory", boxed)]
    pub fn get_category(categories: &ParserCategories, cat_name: Name) -> LOption<ParserCategory> {
        super::get_parser_category(categories, &cat_name)
    }
    /// `isValidSyntaxNodeKind`.
    #[lean_obj::lean_export("Lean.Parser.isValidSyntaxNodeKind", boxed)]
    pub fn is_valid_syntax_node_kind(env: LeanEnvironment, k: Name) -> bool {
        super::is_valid_syntax_node_kind(&env, &k)
    }
    /// `commandParser`.
    #[lean_obj::lean_export("Lean.Parser.commandParser")]
    pub fn command_parser(rbp: Nat) -> Parser {
        super::command_parser(rbp)
    }
    /// `withOpen`.
    #[lean_obj::lean_export("Lean.Parser.withOpen")]
    pub fn with_open(p: Parser) -> Parser {
        super::with_open(p)
    }
    /// `withOpenDecl`.
    #[lean_obj::lean_export("Lean.Parser.withOpenDecl")]
    pub fn with_open_decl(p: Parser) -> Parser {
        super::with_open_decl(p)
    }
    /// `withSetOption`.
    #[lean_obj::lean_export("Lean.Parser.withSetOption")]
    pub fn with_set_option(p: Parser) -> Parser {
        super::with_set_option(p)
    }
    /// `withSetOptionValue`.
    #[lean_obj::lean_export("Lean.Parser.withSetOptionValue")]
    pub fn with_set_option_value(p: Parser) -> Parser {
        super::with_set_option_value(p)
    }
    /// `parserOfStack`.
    #[lean_obj::lean_export("Lean.Parser.parserOfStack")]
    pub fn parser_of_stack(offset: Nat, prec: Nat) -> Parser {
        super::parser_of_stack(offset, prec)
    }
}

// ---------------------------------------------------------------------------------------------
// Tokens, categories and parser names from the elaborator (Extension.lean: addToken,
// registerParserCategory, getParserPriority, resolveParserName)

mod token_imports {

    /// `ofExcept x` at `AttrM` over `Except String TokenTable`: the value, else `throwError` of
    /// the message (`ToMessageData String`).
    pub fn of_except_attr(
        m: &mut lean_types::monad::CoreM<'_>,
        x: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        use lean_types::init::prelude::{Except, ExceptView};
        match Except::<lean_obj::LString, lean_obj::Obj>::from_obj(x).view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => crate::core::rt::monad_env::throw_error(
                m,
                crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
            ),
        }
    }

    /// `parserExtension.add entry kind` at `AttrM`: `modifyEnv (ext.addCore · entry kind (←
    /// getCurrNamespace))`, the namespace `CoreM`'s.
    pub fn scoped_add(
        m: &mut lean_types::monad::CoreM<'_>,
        ext: lean_obj::Obj,
        b: lean_obj::Obj,
        kind: u8,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let ns = m.ctx().to_cold().curr_namespace().clone();
        let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
            lean_obj::Obj,
            lean_obj::Obj,
            lean_obj::Obj,
        >::from_obj(ext);
        m.modify_env(|env| {
            crate::env::scoped_env_extension::add_core(
                env,
                ext,
                b,
                lean_types::lean::attributes::AttributeKind::from_repr(kind),
                ns,
            )
        });
        Ok(lean_obj::Obj::boxed(0))
    }
}

/// `addToken tk kind`: the token checked against the extension's token table, then added as an
/// entry of the parser extension.
pub fn add_token(
    m: &mut lean_types::monad::CoreM<'_>,
    tk: LString,
    kind: u8,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::parser::extension::EntryApi;
    use slean_core_free::env_of;
    let env = env_of(m);
    let tokens = ext_state(&env).tokens().clone();
    token_imports::of_except_attr(m, add_token_config(tokens, &tk).into_obj())?;
    let ext = crate::lean_globals::lean::parser::extension::PARSER_EXTENSION
        .get()
        .clone()
        .into_obj();
    token_imports::scoped_add(m, ext, Entry::token(tk).into_obj(), kind)?;
    Ok(())
}

mod slean_core_free {
    /// `getEnv` at `CoreM`.
    pub fn env_of(
        m: &lean_types::monad::CoreM<'_>,
    ) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::core_m::StateApi as _;
        m.with_state(|s| s.env().clone())
    }
}

/// `registerParserCategory env attrName catName behavior ref`: the category, and the dynamic
/// parser attribute `attrName` for it.
pub fn register_parser_category(
    env: LeanEnvironment,
    attr_name: Name,
    cat_name: Name,
    behavior: LeadingIdentBehavior,
    r#ref: Name,
) -> IoResult<LeanEnvironment> {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    let env = io_of_except(add_parser_category(env, &cat_name, &r#ref, behavior))?;
    let args = List::from_vec(vec![
        DataValue::of_name(attr_name),
        DataValue::of_name(cat_name),
    ]);
    crate::env::attributes::register_attribute_of_builder(
        env,
        b::name(&["parserAttr"]),
        r#ref,
        args,
    )
}

/// `resolveParserName id` at `CoreM`.
pub fn resolve_parser_name_core_m(
    m: &mut lean_types::monad::CoreM<'_>,
    id: &Syntax,
) -> Result<List<ParserResolution>, lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let env = slean_core_free::env_of(m);
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    let cold = m.ctx().to_cold();
    let r = resolve_parser_name_core(&env, &opts, cold.curr_namespace(), cold.open_decls(), id);
    Ok(List::from_vec(r))
}

/// Port entries of the elaborator-facing Extension functions.
pub mod token_entries {
    use super::*;

    /// `addToken`.
    #[lean_obj::lean_export("Lean.Parser.addToken", boxed, repr(x1 = u8))]
    pub fn add_token(
        m: &mut lean_types::monad::CoreM<'_>,
        tk: LString,
        kind: lean_types::lean::attributes::AttributeKind,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        super::add_token(m, tk, kind as u8)
    }
    /// `registerParserCategory`.
    #[lean_obj::lean_export("Lean.Parser.registerParserCategory", io, boxed, repr(x3 = u8))]
    pub fn register_parser_category(
        env: LeanEnvironment,
        attr_name: Name,
        cat_name: Name,
        behavior: LeadingIdentBehavior,
        r#ref: Name,
    ) -> IoResult<LeanEnvironment> {
        super::register_parser_category(env, attr_name, cat_name, behavior, r#ref)
    }
}

/// `Internal.isStage0 ()`: slean's runtime answers false (slean-rt-core's
/// `lean_internal_is_stage0`, which has no C symbol to import).
fn is_stage0() -> bool {
    false
}

// ---------------------------------------------------------------------------------------------
// Parser descriptions (Extension.lean: compileParserDescr), run for every `syntax` declaration and
// every imported module's parser entries

/// `compileParserDescrCore env opts aliases categories d`: the parser a description denotes:
/// aliases from `aliases`, combinators, parser declarations evaluated in `env`
/// (`mkParserOfConstantAux`, compiling their descriptions the same way) and categories.
pub fn compile_parser_descr_core(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    aliases: &NameMap<Obj>,
    categories: &ParserCategories,
    d: &lean_types::init::prelude::ParserDescr,
) -> Result<Parser, String> {
    use lean_types::init::prelude::ParserDescrView as V;
    let visit = |d: &lean_types::init::prelude::ParserDescr| {
        compile_parser_descr_core(env, opts, aliases, categories, d)
    };
    Ok(match d.view() {
        V::Const { name } => Parser::from_obj(alias_table_get_const(aliases, name)?),
        V::Unary { name, p } => {
            let f = alias_table_get_unary(aliases, name)?;
            let p = visit(p)?;
            Parser::from_obj(lean_obj::closure::Closure::from_obj(f).apply1(p.into_obj()))
        }
        V::Binary { name, p1, p2 } => {
            let f = alias_table_get_binary(aliases, name)?;
            let p1 = visit(p1)?;
            let p2 = visit(p2)?;
            Parser::from_obj(
                lean_obj::closure::Closure::from_obj(f).apply2(p1.into_obj(), p2.into_obj()),
            )
        }
        V::Node { kind, prec, p } => {
            let p = visit(p)?;
            super::entries::leading_node(kind.clone(), prec.clone(), p)
        }
        V::NodeWithAntiquot { name, kind, p } => {
            let p = visit(p)?;
            super::entries::with_cache(
                kind.clone(),
                super::entries::node_with_antiquot(name.clone(), kind.clone(), p, true),
            )
        }
        V::SepBy {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = visit(p)?;
            let psep = visit(psep)?;
            super::entries::sep_by(p, sep.clone(), psep, allow_trailing_sep)
        }
        V::SepBy1 {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = visit(p)?;
            let psep = visit(psep)?;
            super::entries::sep_by1(p, sep.clone(), psep, allow_trailing_sep)
        }
        V::TrailingNode {
            kind,
            prec,
            lhs_prec,
            p,
        } => {
            let p = visit(p)?;
            super::entries::trailing_node(kind.clone(), prec.clone(), lhs_prec.clone(), p)
        }
        V::Symbol { val } => super::entries::symbol(val.clone()),
        V::NonReservedSymbol { val, include_ident } => {
            super::entries::non_reserved_symbol(val.clone(), include_ident)
        }
        V::UnicodeSymbol {
            val,
            ascii_val,
            preserve_for_pp,
        } => super::entries::unicode_symbol(val.clone(), ascii_val.clone(), preserve_for_pp),
        V::Parser { decl_name } => mk_parser_of_constant_unsafe(env, opts, decl_name, &visit)?.1,
        V::Cat { cat_name, rbp } => match get_parser_category(categories, cat_name).get() {
            Some(_) => super::entries::category_parser(cat_name.clone(), rbp.clone()),
            None => return Err(unknown_category(cat_name)),
        },
    })
}

/// `compileParserDescr categories d` (ImportM, its context `ctx`): `compileParserDescrCore` over
/// the context's environment and options and the parser alias table.
pub fn compile_parser_descr(
    categories: &ParserCategories,
    d: &lean_types::init::prelude::ParserDescr,
    ctx: &lean_types::lean::environment::Context,
) -> IoResult<Parser> {
    use lean_types::lean::environment::ContextApi as _;
    let aliases =
        alias_table(crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get())?;
    compile_parser_descr_core(ctx.env(), ctx.opts(), &aliases, categories, d).map_err(user_error)
}

/// Port entry of `compileParserDescr`.
pub mod descr_entries {
    use super::*;

    /// `compileParserDescr` (ImportM: its context `ctx`).
    #[lean_obj::lean_export("Lean.Parser.compileParserDescr", io, boxed)]
    pub fn compile_parser_descr(
        categories: ParserCategories,
        d: lean_types::init::prelude::ParserDescr,
        ctx: &lean_types::lean::environment::Context,
    ) -> IoResult<Parser> {
        super::compile_parser_descr(&categories, &d, ctx)
    }

    /// `compileParserDescrCore`.
    #[lean_obj::lean_export("Lean.Parser.compileParserDescrCore")]
    pub fn compile_parser_descr_core(
        env: LeanEnvironment,
        opts: lean_types::lean::data::options::Options,
        aliases: Obj,
        categories: ParserCategories,
        d: lean_types::init::prelude::ParserDescr,
    ) -> Except<LString, Parser> {
        except_of(super::compile_parser_descr_core(
            &env,
            &opts,
            NameMap::cast_ref(&aliases),
            &categories,
            &d,
        ))
    }
}

/// `mkParserOfConstantCore env opts aliases categories constName`: whether the parser declaration
/// `constName` of `env` is a leading parser, and the parser (descriptions compiled by
/// `compileParserDescrCore`).
pub fn mk_parser_of_constant_core(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    aliases: &NameMap<Obj>,
    categories: &ParserCategories,
    const_name: &Name,
) -> Result<(bool, Parser), String> {
    mk_parser_of_constant_unsafe(env, opts, const_name, &|d| {
        compile_parser_descr_core(env, opts, aliases, categories, d)
    })
}

/// `mkParserOfConstant categories constName` (ImportM, its context `ctx`): `mkParserOfConstantCore`
/// over the context's environment and options and the parser alias table.
pub fn mk_parser_of_constant(
    categories: &ParserCategories,
    const_name: &Name,
    ctx: &lean_types::lean::environment::Context,
) -> IoResult<(bool, Parser)> {
    use lean_types::lean::environment::ContextApi as _;
    let aliases =
        alias_table(crate::lean_globals::lean::parser::extension::PARSER_ALIASES_REF.get())?;
    mk_parser_of_constant_core(ctx.env(), ctx.opts(), &aliases, categories, const_name)
        .map_err(user_error)
}

mod lazy_imports {
    lean_obj::import! {
        pub pap fn lazy_parser_lam_0_pap(env: lean_obj::Obj, opts: lean_obj::Obj, aliases: lean_obj::Obj, categories: lean_obj::Obj, decl_name: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__0" / 6;
        pub pap fn lazy_parser_lam_1_pap(p: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__1___boxed" / 2;
        pub pap fn lazy_parser_lam_2_pap(p: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__2___boxed" / 2;
        pub pap fn lazy_parser_lam_3_pap(p: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Parser_Extension_0__Lean_Parser_mkLazyImportedParser___lam__3___boxed" / 3;
    }
}

/// The parser of an imported parser declaration, compiled on first use.
type LazyParser = lean_obj::LThunk<Except<LString, Parser>>;

/// `mkLazyImportedParser env opts aliases categories declName firstTokens` (private): a parser for
/// the imported parser declaration `declName` that evaluates and compiles the declaration on first
/// use (a thunk the parser's collectors and function share); its `firstTokens` are the imported
/// entry's.
pub fn mk_lazy_imported_parser(
    env: LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
    aliases: Obj,
    categories: ParserCategories,
    decl_name: Name,
    first_tokens: FirstTokens,
) -> Parser {
    let p = LazyParser::mk(lazy_imports::lazy_parser_lam_0_pap(
        env.into_obj(),
        opts.into_obj(),
        aliases,
        categories.into_obj(),
        decl_name.into_obj(),
    ));
    let info = ParserInfo::mk(
        lazy_imports::lazy_parser_lam_1_pap(p.clone().into_obj()).into_obj(),
        lazy_imports::lazy_parser_lam_2_pap(p.clone().into_obj()).into_obj(),
        first_tokens,
    );
    b::mk_parser(info, lazy_imports::lazy_parser_lam_3_pap(p.into_obj()))
}

/// The parser a forced lazy parser holds, else its error.
fn forced(p: &LazyParser) -> Result<&Parser, &LString> {
    use lean_types::init::prelude::ExceptView;
    match p.get().view() {
        ExceptView::Ok { a0 } => Ok(a0),
        ExceptView::Error { a0 } => Err(a0),
    }
}

/// `ParserExtension.OLeanEntry.toEntry s e` (private, ImportM): an imported entry, its parser
/// compiled on first use (`mkLazyImportedParser`, the entry's `leading` and `firstTokens` standing
/// in for the parser's until then).
pub fn olean_entry_to_entry(
    s: &State,
    e: &lean_types::lean::parser::extension::OLeanEntry,
    ctx: &lean_types::lean::environment::Context,
) -> Entry {
    use lean_types::lean::environment::ContextApi as _;
    use lean_types::lean::parser::extension::{EntryApi as _, OLeanEntryView as V};
    match e.view() {
        V::Token { val } => Entry::token(val.clone()),
        V::Kind { val } => Entry::kind(val.clone()),
        V::Category {
            cat_name,
            decl_name,
            behavior,
        } => Entry::category(cat_name.clone(), decl_name.clone(), behavior),
        V::Parser {
            cat_name,
            decl_name,
            leading,
            first_tokens,
            prio,
        } => {
            let p = mk_lazy_imported_parser(
                ctx.env().clone(),
                ctx.opts().clone(),
                s.aliases().clone(),
                s.categories().clone(),
                decl_name.clone(),
                first_tokens.clone(),
            );
            Entry::parser(
                cat_name.clone(),
                decl_name.clone(),
                leading,
                p,
                prio.clone(),
            )
        }
    }
}

/// Port entries of the imported entries.
pub mod olean_entries {
    use super::*;

    /// `mkParserOfConstant`.
    #[lean_obj::lean_export("Lean.Parser.mkParserOfConstant", io, boxed)]
    pub fn mk_parser_of_constant(
        categories: ParserCategories,
        const_name: Name,
        ctx: &lean_types::lean::environment::Context,
    ) -> IoResult<Prod<lean_types::Boxed<bool>, Parser>> {
        use lean_types::BoxedApi as _;
        let (leading, p) = super::mk_parser_of_constant(&categories, &const_name, ctx)?;
        Ok(Prod::new(lean_types::Boxed::new(leading), p))
    }

    /// `mkParserOfConstantCore`.
    #[lean_obj::lean_export("Lean.Parser.mkParserOfConstantCore")]
    pub fn mk_parser_of_constant_core(
        env: LeanEnvironment,
        opts: lean_types::lean::data::options::Options,
        aliases: Obj,
        categories: ParserCategories,
        const_name: Name,
    ) -> Except<LString, Prod<lean_types::Boxed<bool>, Parser>> {
        use lean_types::BoxedApi as _;
        except_of(
            super::mk_parser_of_constant_core(
                &env,
                &opts,
                NameMap::cast_ref(&aliases),
                &categories,
                &const_name,
            )
            .map(|(leading, p)| Prod::new(lean_types::Boxed::new(leading), p)),
        )
    }

    /// `mkLazyImportedParser` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser")]
    pub fn mk_lazy_imported_parser(
        env: LeanEnvironment,
        opts: lean_types::lean::data::options::Options,
        aliases: Obj,
        categories: ParserCategories,
        decl_name: Name,
        first_tokens: FirstTokens,
    ) -> Parser {
        super::mk_lazy_imported_parser(env, opts, aliases, categories, decl_name, first_tokens)
    }

    /// `mkLazyImportedParser._lam_0`: the thunk's computation, `mkParserOfConstantCore`'s parser
    /// or its error prefixed with the declaration's name.
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_0"
    )]
    pub fn mk_lazy_imported_parser_lam_0(
        env: LeanEnvironment,
        opts: lean_types::lean::data::options::Options,
        aliases: Obj,
        categories: ParserCategories,
        decl_name: Name,
        _unit: Obj,
    ) -> Except<LString, Parser> {
        except_of(
            super::mk_parser_of_constant_core(
                &env,
                &opts,
                NameMap::cast_ref(&aliases),
                &categories,
                &decl_name,
            )
            .map(|(_, p)| p)
            .map_err(|e| {
                format!(
                    "failed to load parser `{}`: {e}",
                    super::name_to_string(&decl_name)
                )
            }),
        )
    }

    /// `mkLazyImportedParser._lam_1`: `collectTokens`, the forced parser's (none on an error).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_1",
        boxed
    )]
    pub fn mk_lazy_imported_parser_lam_1(p: &Obj, tks: Obj) -> Obj {
        match super::forced(super::LazyParser::cast_ref(p)) {
            Ok(p) => lean_obj::closure::Closure::cast_ref(p.info().collect_tokens()).apply1(tks),
            Err(_) => tks,
        }
    }

    /// `mkLazyImportedParser._lam_2`: `collectKinds`, the forced parser's (none on an error).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_2",
        boxed
    )]
    pub fn mk_lazy_imported_parser_lam_2(p: &Obj, ks: Obj) -> Obj {
        match super::forced(super::LazyParser::cast_ref(p)) {
            Ok(p) => lean_obj::closure::Closure::cast_ref(p.info().collect_kinds()).apply1(ks),
            Err(_) => ks,
        }
    }

    /// `mkLazyImportedParser._lam_3`: the parser function, the forced parser's (an unexpected
    /// error on an error).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_3",
        boxed
    )]
    pub fn mk_lazy_imported_parser_lam_3(p: &Obj, c: ParserContext, s: ParserState) -> ParserState {
        match super::forced(super::LazyParser::cast_ref(p)) {
            Ok(p) => super::super::types::run(&b::pfn(p), &c, s),
            Err(e) => super::super::types::mk_unexpected_error(s, e.clone(), List::nil(), true),
        }
    }
    /// `ParserExtension.OLeanEntry.toEntry` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Extension.0.Lean.Parser.ParserExtension.OLeanEntry.toEntry",
        io,
        boxed
    )]
    pub fn olean_entry_to_entry(
        s: State,
        e: lean_types::lean::parser::extension::OLeanEntry,
        ctx: &lean_types::lean::environment::Context,
    ) -> IoResult<Entry> {
        Ok(super::olean_entry_to_entry(&s, &e, ctx))
    }
}

// ---------------------------------------------------------------------------------------------
// The parser attribute (Extension.lean: ParserAttribute.add), run for every `syntax` declaration

mod attr_imports {
    /// `throwError msg` at `AttrM`: slean_core's (`CoreM`'s error context).
    pub fn throw_error(
        m: &mut lean_types::monad::CoreM<'_>,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::core::rt::monad_env::throw_error(m, msg)
    }
}

fn msg_text(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// `↑s : MessageData` (`ofFormat (format s)`).
fn msg_of_string(s: LString) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(s))
}

/// `ParserAttribute.add attrName catName declName stx attrKind` (private): the parser `declName`
/// added to the category `catName`, its tokens and kinds registered, then the attribute hooks.
pub fn parser_attribute_add(
    m: &mut lean_types::monad::CoreM<'_>,
    cat_name: Name,
    decl_name: Name,
    stx: lean_types::init::prelude::Syntax,
    attr_kind: u8,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::exception::{ExceptionApi as _, ExceptionView};
    use lean_types::lean::message::MessageDataApi as _;
    use lean_types::lean::parser::extension::EntryApi as _;
    use lean_types::lean::parser::types::{ParserApi as _, ParserInfoApi as _};
    use slean_core_free::env_of;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let prio = crate::env::attributes::get_prio(m, stx)?;
    let env = env_of(m);
    let categories = ext_state(&env).categories().clone();
    // `liftM` of the ImportM computation: its context from the environment and the options
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    let import_ctx = {
        use lean_types::lean::environment::ContextApi as _;
        lean_types::lean::environment::Context::mk(env.clone(), opts)
    };
    let (leading, parser) = match mk_parser_of_constant(&categories, &decl_name, &import_ctx) {
        Ok(r) => r,
        Err(e) => {
            let r = m.ctx().r#ref().clone();
            let msg = msg_of_string(slean_init::system::init::system::io_error::to_string(e));
            return Err(lean_types::lean::exception::Exception::error(r, msg));
        }
    };
    let info = parser.info().clone();
    let tokens: List<LString> = List::from_obj(
        lean_obj::closure::Closure::from_obj(info.collect_tokens().clone())
            .apply1(List::<LString>::nil().into_obj()),
    );
    for token in tokens.iter() {
        match add_token(m, token.clone(), attr_kind) {
            Ok(()) => {}
            Err(ex) => {
                if let ExceptionView::Error { msg, .. } = ex.view() {
                    let msg = [
                        msg_text("invalid parser `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false,
                        ),
                        msg_text("`, "),
                        msg.clone(),
                    ]
                    .into_iter()
                    .reduce(lean_types::lean::message::MessageData::compose)
                    .unwrap();
                    attr_imports::throw_error(m, msg)?;
                    return Ok(());
                }
                return Err(ex);
            }
        }
    }
    let kinds: PersistentHashMap<Name, Obj> = PersistentHashMap::from_obj(
        lean_obj::closure::Closure::from_obj(info.collect_kinds().clone())
            .apply1(PersistentHashMap::<Name, Obj>::empty().into_obj()),
    );
    let kinds: Vec<Name> = kinds.foldl(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    for kind in kinds {
        modify_env(m, |env| add_syntax_node_kind(env, kind));
    }
    let entry = Entry::parser(
        cat_name.clone(),
        decl_name.clone(),
        leading,
        parser.clone(),
        prio.clone(),
    );
    match add_parser(categories, &cat_name, &decl_name, leading, &parser, &prio).view() {
        lean_types::init::prelude::ExceptView::Error { a0: ex } => {
            attr_imports::throw_error(m, msg_of_string(ex.clone()))?;
            return Ok(());
        }
        lean_types::init::prelude::ExceptView::Ok { .. } => {
            let ext = crate::lean_globals::lean::parser::extension::PARSER_EXTENSION
                .get()
                .clone()
                .into_obj();
            token_imports::scoped_add(m, ext, entry.into_obj(), attr_kind)?;
        }
    }
    run_parser_attribute_hooks(m, cat_name, decl_name, false)
}

/// Port entry of `ParserAttribute.add`.
pub mod attr_entries {
    use super::*;

    /// `ParserAttribute.add` (private).
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.ParserAttribute.add", boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, void), red_arg_boxed, repr(x4 = u8))]
    pub fn parser_attribute_add(
        m: &mut lean_types::monad::CoreM<'_>,
        _attr_name: &Name,
        cat_name: Name,
        decl_name: Name,
        stx: lean_types::init::prelude::Syntax,
        attr_kind: lean_types::lean::attributes::AttributeKind,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        super::parser_attribute_add(m, cat_name, decl_name, stx, attr_kind as u8)
    }
}

/// `modifyEnv f` at `CoreM`: also resets `Core.State.cache`.
fn modify_env(
    m: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(LeanEnvironment) -> LeanEnvironment,
) {
    use lean_types::lean::core_m::StateApi as _;
    let cache = crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.state().update(|s| {
        let env = s.env().clone();
        s.with_env(f(env)).with_cache(cache)
    });
}

// ---------------------------------------------------------------------------------------------
// Builtin parser declarations (Extension.lean: declareBuiltinParser, declareLeadingBuiltinParser,
// declareTrailingBuiltinParser)

mod declare_imports {
    lean_obj::import! {
        /// `toExpr n` for a name (`Name.toExprAux`, private).
        pub fn name_to_expr(n: lean_types::init::prelude::Name) -> lean_types::lean::expr::Expr =
            "l___private_Lean_ToExpr_0__Lean_Name_toExprAux";
    }
}

/// `declareBuiltinParser addFnName catName declName prio`: the builtin initializer
/// `addFnName catName declName declName prio`.
pub fn declare_builtin_parser(
    m: &mut lean_types::monad::CoreM<'_>,
    add_fn_name: Name,
    cat_name: Name,
    decl_name: Name,
    prio: Nat,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::expr::{Expr, ExprApi as _};
    let c = |n: Name| Expr::r#const(n, List::nil());
    let val = [
        declare_imports::name_to_expr(cat_name),
        declare_imports::name_to_expr(decl_name.clone()),
        c(decl_name.clone()),
        crate::data::vocab::expr::mk_raw_nat_lit(prio),
    ]
    .into_iter()
    .fold(c(add_fn_name), Expr::app);
    crate::compiler_ir::compiler::init_attr::declare_builtin(m, decl_name, val).map(|_| ())
}

/// Port entries of the builtin parser declarations.
pub mod declare_entries {
    use super::*;
    type R = Result<(), lean_types::lean::exception::Exception>;

    /// `declareBuiltinParser`.
    #[lean_obj::lean_export("Lean.Parser.declareBuiltinParser", boxed, types(ret = "()"))]
    pub fn declare_builtin_parser(
        m: &mut lean_types::monad::CoreM<'_>,
        add_fn_name: Name,
        cat_name: Name,
        decl_name: Name,
        prio: Nat,
    ) -> R {
        super::declare_builtin_parser(m, add_fn_name, cat_name, decl_name, prio)
    }
    /// `declareLeadingBuiltinParser`.
    #[lean_obj::lean_export("Lean.Parser.declareLeadingBuiltinParser", boxed, types(ret = "()"))]
    pub fn declare_leading_builtin_parser(
        m: &mut lean_types::monad::CoreM<'_>,
        cat_name: Name,
        decl_name: Name,
        prio: Nat,
    ) -> R {
        let add = b::name(&["Lean", "Parser", "addBuiltinLeadingParser"]);
        super::declare_builtin_parser(m, add, cat_name, decl_name, prio)
    }
    /// `declareTrailingBuiltinParser`.
    #[lean_obj::lean_export("Lean.Parser.declareTrailingBuiltinParser", boxed, types(ret = "()"))]
    pub fn declare_trailing_builtin_parser(
        m: &mut lean_types::monad::CoreM<'_>,
        cat_name: Name,
        decl_name: Name,
        prio: Nat,
    ) -> R {
        let add = b::name(&["Lean", "Parser", "addBuiltinTrailingParser"]);
        super::declare_builtin_parser(m, add, cat_name, decl_name, prio)
    }
}

/// `mkParserOfConstantUnsafe constName compileParserDescr` (ImportM, its context `ctx`): whether
/// the constant (a `Parser`, `TrailingParser`, `ParserDescr` or `TrailingParserDescr`) is a
/// leading parser, and its parser (`evalConst`, descriptions compiled by `compileParserDescr`).
/// The four parser types `mkParserOfConstantUnsafe` dispatches on.
static TRAILING_PARSER_TYPE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| b::name(&["Lean", "Parser", "TrailingParser"]));
static PARSER_TYPE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| b::name(&["Lean", "Parser", "Parser"]));
static PARSER_DESCR_TYPE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| b::name(&["Lean", "ParserDescr"]));
static TRAILING_PARSER_DESCR_TYPE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| b::name(&["Lean", "TrailingParserDescr"]));

pub fn mk_parser_of_constant_unsafe(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    const_name: &Name,
    compile: &dyn Fn(&lean_types::init::prelude::ParserDescr) -> Result<Parser, String>,
) -> Result<(bool, Parser), String> {
    use lean_types::lean::expr::ExprView;
    let shown = || {
        slean_init::core_data::init::data::to_string::name::name_to_string(const_name.clone(), true)
            .as_str()
            .to_string()
    };
    let Some(info) = crate::env::environment::find_q(env.clone(), const_name.clone(), false)
        .get()
        .cloned()
    else {
        return Err(format!("Unknown constant `{}`", shown()));
    };
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let head = match ty.view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => Name::anonymous(),
    };
    let is = |n: &'static lean_obj::LeanLazy<Name>| head == *n.get();
    // `env.evalConst α opts constName`
    let eval = || -> Result<Obj, String> {
        match crate::env::environment::eval_const(env, opts, const_name, true).view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
            lean_types::init::prelude::ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
            _ => unreachable!(),
        }
    };
    let compile_descr = |d: Obj| compile(lean_types::init::prelude::ParserDescr::cast_ref(&d));
    if is(&TRAILING_PARSER_TYPE) {
        Ok((false, Parser::from_obj(eval()?)))
    } else if is(&PARSER_TYPE) {
        Ok((true, Parser::from_obj(eval()?)))
    } else if is(&PARSER_DESCR_TYPE) {
        Ok((true, compile_descr(eval()?)?))
    } else if is(&TRAILING_PARSER_DESCR_TYPE) {
        Ok((false, compile_descr(eval()?)?))
    } else {
        Err(format!(
            "unexpected parser type at `{}` (`ParserDescr`, `TrailingParserDescr`, `Parser` or `TrailingParser` expected)",
            shown()
        ))
    }
}

/// Port entry of `mkParserOfConstantUnsafe`.
pub mod of_constant_entries {
    use super::*;

    /// `Lean.Parser.mkParserOfConstantUnsafe env opts constName compileParserDescr`, the
    /// description compiler a closure (`ParserDescr → Except String Parser`).
    #[lean_obj::lean_export("Lean.Parser.mkParserOfConstantUnsafe", boxed)]
    pub fn mk_parser_of_constant_unsafe(
        env: LeanEnvironment,
        opts: &lean_types::lean::data::options::Options,
        const_name: Name,
        compile: Obj,
    ) -> Except<LString, Prod<lean_types::Boxed<bool>, Parser>> {
        use lean_types::init::prelude::ExceptView;
        let compile = lean_obj::closure::Closure::from_obj(compile);
        let r = super::mk_parser_of_constant_unsafe(&env, opts, &const_name, &|d| {
            let r = Except::<LString, Parser>::from_obj(compile.apply1(d.clone().into_obj()));
            match r.view() {
                ExceptView::Ok { a0 } => Ok(a0.clone()),
                ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
            }
        });
        except_of(r.map(|(b, p)| Prod::new(lean_types::Boxed::new(b), p)))
    }
}

/// Port entry of `resolveParserName` (`CoreM`).
pub mod resolve_entries {
    use super::*;

    /// `Lean.Parser.resolveParserName id`: `resolveParserNameCore` over the environment, options,
    /// current namespace and open declarations of `CoreM`.
    #[lean_obj::lean_export("Lean.Parser.resolveParserName", boxed)]
    pub fn resolve_parser_name_in_core(
        m: &mut lean_types::monad::CoreM<'_>,
        id: lean_types::init::prelude::TSyntax,
    ) -> Result<List<ParserResolution>, lean_types::lean::exception::Exception> {
        use lean_types::init::prelude::TSyntaxApi as _;
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let env = m.with_state(|s| s.env().clone());
        let cold = m.ctx().to_cold().clone();
        let rs = super::resolve_parser_name_core(
            &env,
            cold.options(),
            cold.curr_namespace(),
            cold.open_decls(),
            id.raw(),
        );
        Ok(List::from_vec(rs))
    }
}

lean_obj::import! {
    pap fn eval_inside_quot_fn(f: lean_obj::closure::Closure, decl_name: Name) -> lean_obj::closure::Closure =
        "l_Lean_Parser_evalInsideQuot___lam__1" / 4;
}

/// `evalInsideQuot declName p` (src/Lean/Parser/Extension.lean): `withFn` of the function that,
/// inside a quotation and with `internal.parseQuotWithCurrentStage` set, runs the current stage's
/// `declName` (its lambda, still Lean's, a native closure here).
#[lean_obj::lean_export("Lean.Parser.evalInsideQuot")]
pub fn eval_inside_quot(decl_name: Name, p: Parser) -> Parser {
    use lean_obj::Value as _;
    let f = eval_inside_quot_fn(
        lean_obj::closure::Closure::from_obj(p.r#fn().clone()),
        decl_name,
    );
    p.with_fn(f.into_obj())
}

lean_obj::import! {
    pap fn parser_attr_add(cat_name: Name) -> lean_obj::closure::Closure =
        "l_Lean_Parser_mkParserAttributeImpl___lam__0___boxed" / 7;
    pap fn parser_attr_erase(attr_name: Name) -> lean_obj::closure::Closure =
        "l_Lean_Parser_registerBuiltinParserAttribute___lam__0___boxed" / 5;
}

/// `mkParserAttributeImpl attrName catName ref : AttributeImpl` (src/Lean/Parser/Extension.lean):
/// the attribute `attrName` adding parsers to `catName` after compilation, its `add` and `erase`
/// native closures of their lambdas (Lean's).
#[lean_obj::lean_export("Lean.Parser.mkParserAttributeImpl")]
pub fn mk_parser_attribute_impl(
    attr_name: Name,
    cat_name: Name,
    r#ref: Name,
) -> lean_types::lean::attributes::AttributeImpl {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let core = AttributeImplCore::mk(
        r#ref,
        attr_name.clone(),
        LString::new("parser"),
        AttributeApplicationTime::AfterCompilation,
    );
    AttributeImpl::mk(
        core,
        parser_attr_add(cat_name).into_obj(),
        parser_attr_erase(attr_name).into_obj(),
    )
}

/// `registerBuiltinDynamicParserAttribute attrName catName ref`: a builtin parser attribute users
/// can extend.
#[lean_obj::lean_export("Lean.Parser.registerBuiltinDynamicParserAttribute", io, boxed)]
pub fn register_builtin_dynamic_parser_attribute(
    attr_name: Name,
    cat_name: Name,
    r#ref: Name,
) -> IoResult<()> {
    crate::env::attributes::register_builtin_attribute(mk_parser_attribute_impl(
        attr_name, cat_name, r#ref,
    ))
    .map(|_| ())
}

/// `withPosition commandParser`, built once (a closed term).
static TOP_LEVEL_COMMAND_PARSER: lean_obj::LeanLazy<Parser> =
    lean_obj::LeanLazy::new(|| b::with_position(command_parser(Nat::small(0))));

/// `Lean.Parser.topLevelCommandParserFn` (src/Lean/Parser/Module.lean): `(withPosition
/// commandParser).fn`, the position set to enforce the indentation of applications.
#[lean_obj::lean_export("Lean.Parser.topLevelCommandParserFn")]
pub fn top_level_command_parser_fn(c: ParserContext, s: ParserState) -> ParserState {
    super::types::run(&b::pfn(TOP_LEVEL_COMMAND_PARSER.get()), &c, s)
}

lean_obj::import! {
    pap fn builtin_parser_attr_add(attr_name: Name, cat_name: Name) -> lean_obj::closure::Closure =
        "l_Lean_Parser_registerBuiltinParserAttribute___lam__1___boxed" / 8;
}

/// `s` when `n` is `Lean.Parser.Category.s`.
fn category_suffix(n: &Name) -> Option<LString> {
    use lean_types::init::prelude::NameView;
    let str_of = |n: &Name| match n.view() {
        NameView::Str { pre, str } => Some((pre.clone(), str.clone())),
        _ => None,
    };
    let (p3, s) = str_of(n)?;
    let (p2, c) = str_of(&p3)?;
    let (p1, pa) = str_of(&p2)?;
    let (p0, l) = str_of(&p1)?;
    let anonymous = matches!(p0.view(), NameView::Anonymous);
    (anonymous && l.as_str() == "Lean" && pa.as_str() == "Parser" && c.as_str() == "Category")
        .then_some(s)
}

/// `registerBuiltinParserAttribute attrName declName behavior ref`
/// (src/Lean/Parser/Extension.lean): the builtin parser category named by
/// `declName = Lean.Parser.Category.c` and its builtin attribute `attrName`.
#[lean_obj::lean_export("Lean.Parser.registerBuiltinParserAttribute", io, boxed, repr(x2 = u8))]
pub fn register_builtin_parser_attribute(
    attr_name: Name,
    decl_name: Name,
    behavior: lean_types::lean::parser::basic::LeadingIdentBehavior,
    r#ref: Name,
) -> IoResult<()> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let Some(s) = category_suffix(&decl_name) else {
        return Err(user_error(
            "`declName` should be in Lean.Parser.Category".into(),
        ));
    };
    let cat_name = Name::str(Name::anonymous(), s);
    add_builtin_parser_category(cat_name.clone(), decl_name, behavior)?;
    let core = AttributeImplCore::mk(
        r#ref,
        attr_name.clone(),
        LString::new("Builtin parser"),
        AttributeApplicationTime::AfterCompilation,
    );
    let attr = AttributeImpl::mk(
        core,
        builtin_parser_attr_add(attr_name.clone(), cat_name).into_obj(),
        parser_attr_erase(attr_name).into_obj(),
    );
    crate::env::attributes::register_builtin_attribute(attr).map(|_| ())
}

/// `evalParserConst declName evalFallback? ctx s` (src/Lean/Parser/Extension.lean): the parser of
/// the constant `declName` (its tokens registered first, as it may be in no category yet), compiled
/// with the parser extension's categories and aliases, else the fallback, else an unexpected error.
#[lean_obj::lean_export("Lean.Parser.evalParserConst")]
pub fn eval_parser_const(
    decl_name: Name,
    eval_fallback: LOption<Obj>,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    use lean_types::lean::parser::types::ParserContextCoreApi as _;
    let core = c.to_parser_context_core();
    let env = core.to_parser_module_context().env().clone();
    let opts = core.to_parser_module_context().options().clone();
    let st = ext_state(&env);
    let aliases = NameMap::<Obj>::cast_ref(st.aliases());
    match mk_parser_of_constant_core(&env, &opts, aliases, st.categories(), &decl_name) {
        Ok((_, p)) => {
            let collect = lean_obj::closure::Closure::from_obj(p.info().collect_tokens().clone());
            let toks = List::<LString>::from_obj(collect.apply1(List::<LString>::nil().into_obj()));
            let pf = b::pfn(&p);
            super::types::with_reset_cache_fn(
                |c, s| {
                    let core = c.to_parser_context_core().clone();
                    let tokens = toks.iter().fold(core.tokens().clone(), |t, tk| {
                        ::lean_obj::retype(crate::data::data::trie::insert(
                            ::lean_obj::retype(t),
                            tk,
                            ::lean_obj::retype(tk.clone()),
                        ))
                    });
                    super::types::run(&pf, &ParserContext::mk(core.with_tokens(tokens)), s)
                },
                &c,
                s,
            )
        }
        Err(e) => match eval_fallback.get() {
            Some(f) => super::types::run(&lean_obj::closure::Closure::from_obj(f.clone()), &c, s),
            None => super::types::mk_unexpected_error(s, LString::new(&e), List::nil(), true),
        },
    }
}

/// `parserOfStack._lam_0` (src/Lean/Parser/Extension.lean): `({ · with prec })` over the
/// cacheable context, `prec` captured.
#[lean_obj::lean_export("Lean.Parser.parserOfStack._lam_0")]
pub fn parser_of_stack_lam_0(prec: Obj, c: Obj) -> Obj {
    CacheableParserContext::from_obj(c)
        .with_prec(Nat::from_obj(prec))
        .into_obj()
}

lean_obj::import! {
    /// `Lean.declareBuiltinDocStringAndRanges` (src/Lean/BuiltinDocAttr.lean).
    fn declare_builtin_doc_string_and_ranges(m: &mut lean_types::monad::CoreM<'_>, decl_name: Name) -> core::result::Result<Obj, lean_types::lean::exception::Exception> =
        "l_Lean_declareBuiltinDocStringAndRanges"(decl_name, m..2);
}

/// `BuiltinParserAttribute.add attrName catName declName stx kind` (private,
/// src/Lean/Parser/Extension.lean): the builtin parser `declName` declared in `catName` at its
/// priority, then its docstring and ranges, then the parser attribute hooks.
fn builtin_parser_attribute_add(
    m: &mut lean_types::monad::CoreM<'_>,
    attr_name: Name,
    cat_name: Name,
    decl_name: Name,
    stx: lean_types::init::prelude::Syntax,
    kind: u8,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let s =
        |x: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(x));
    let prio = crate::env::attributes::get_prio(m, stx)?;
    // `AttributeKind`: global 0, local 1, scoped 2
    if kind != 0 {
        let k = match kind {
            1 => "local",
            _ => "scoped",
        };
        let msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        s("Invalid attribute scope: Attribute `["),
                        crate::data::vocab::message::message_of_name(attr_name),
                    ),
                    s("]` must be global, not `"),
                ),
                crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::text(LString::new(k)),
                ),
            ),
            s("`"),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    let decl = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&decl);
    let kind_of = match ty.view() {
        ExprView::Const { decl_name: c, .. }
            if *c == b::name(&["Lean", "Parser", "TrailingParser"]) =>
        {
            Some(false)
        }
        ExprView::Const { decl_name: c, .. } if *c == b::name(&["Lean", "Parser", "Parser"]) => {
            Some(true)
        }
        _ => None,
    };
    match kind_of {
        Some(true) => declare_entries::declare_leading_builtin_parser(
            m,
            cat_name.clone(),
            decl_name.clone(),
            prio,
        )?,
        Some(false) => declare_entries::declare_trailing_builtin_parser(
            m,
            cat_name.clone(),
            decl_name.clone(),
            prio,
        )?,
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        s(
                            "Unexpected type for parser declaration: Parsers must have type `Parser` or `TrailingParser`, but `",
                        ),
                        crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                    ),
                    s("` has type"),
                ),
                crate::data::vocab::message_format::indent_expr_port(ty),
            );
            return crate::core::rt::monad_env::throw_error(m, msg);
        }
    }
    declare_builtin_doc_string_and_ranges(m, decl_name.clone())?;
    run_parser_attribute_hooks(m, cat_name, decl_name, true)
}

/// Port entries of the lambdas the parser attributes' `AttributeImpl`s close over (aux decls of
/// src/Lean/Parser/Extension.lean), so their closures are native.
pub mod attr_lams {
    use super::*;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::message::MessageData;

    /// `registerBuiltinParserAttribute._lam_0`, the parser attributes' `erase` (`AttributeImpl`'s
    /// default): ``throwError "Attribute `[{name}]` cannot be erased"``.
    #[lean_obj::lean_export(
        "Lean.Parser.registerBuiltinParserAttribute._lam_0",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn erase_lam_0(
        m: &mut lean_types::monad::CoreM<'_>,
        attr_name: Obj,
        _decl: &Obj,
    ) -> Result<Obj, Exception> {
        let attr_name = Name::from_obj(attr_name);
        let s = |x: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(x))
        };
        let msg = MessageData::compose(
            MessageData::compose(
                s("Attribute `["),
                crate::data::vocab::message::message_of_name(attr_name),
            ),
            s("]` cannot be erased"),
        );
        crate::core::rt::monad_env::throw_error(m, msg)
    }

    /// `registerBuiltinParserAttribute._lam_1`: `fun declName stx kind => liftM $
    /// BuiltinParserAttribute.add attrName catName declName stx kind`.
    #[lean_obj::lean_export(
        "Lean.Parser.registerBuiltinParserAttribute._lam_1",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn builtin_add_lam_1(
        m: &mut lean_types::monad::CoreM<'_>,
        attr_name: Obj,
        cat_name: Obj,
        decl_name: Obj,
        stx: Obj,
        kind: u8,
    ) -> Result<Obj, Exception> {
        super::builtin_parser_attribute_add(
            m,
            Name::from_obj(attr_name),
            Name::from_obj(cat_name),
            Name::from_obj(decl_name),
            lean_types::init::prelude::Syntax::from_obj(stx),
            kind,
        )?;
        Ok(Obj::boxed(0))
    }

    /// `mkParserAttributeImpl._lam_0`: `fun declName stx attrKind => ParserAttribute.add attrName
    /// catName declName stx attrKind` (its `attrName` unused).
    #[lean_obj::lean_export(
        "Lean.Parser.mkParserAttributeImpl._lam_0",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn add_lam_0(
        m: &mut lean_types::monad::CoreM<'_>,
        cat_name: Obj,
        decl_name: Obj,
        stx: Obj,
        kind: u8,
    ) -> Result<Obj, Exception> {
        super::parser_attribute_add(
            m,
            Name::from_obj(cat_name),
            Name::from_obj(decl_name),
            lean_types::init::prelude::Syntax::from_obj(stx),
            kind,
        )?;
        Ok(Obj::boxed(0))
    }
}

/// `internal.parseQuotWithCurrentStage` and `interpreter.prefer_native`, the option names
/// `evalInsideQuot`'s function reads and sets (persistent statics).
static PARSE_QUOT_WITH_CURRENT_STAGE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| b::name(&["internal", "parseQuotWithCurrentStage"]));
static INTERPRETER_PREFER_NATIVE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| b::name(&["interpreter", "prefer_native"]));

/// Port entry of `evalInsideQuot._lam_1` (aux decl), the function `evalInsideQuot declName p`
/// gives the parser: inside a quotation, unless suppressed, with
/// `internal.parseQuotWithCurrentStage` (default false) set and `declName` in the environment,
/// `declName` evaluated in the current stage (`evalParserConst`, falling back to `f`) under
/// `interpreter.prefer_native := false`; else `f`.
#[lean_obj::lean_export("Lean.Parser.evalInsideQuot._lam_1")]
pub fn eval_inside_quot_lam_1(f: Obj, decl_name: Obj, c: Obj, s: Obj) -> Obj {
    use lean_types::lean::parser::types::{
        CacheableParserContextApi as _, ParserContextCoreApi as _, ParserModuleContextApi as _,
    };
    let f = Closure::from_obj(f);
    let decl_name = Name::from_obj(decl_name);
    let c = ParserContext::from_obj(c);
    let s = ParserState::from_obj(s);
    let core = c.to_parser_context_core();
    let cc = core.to_cacheable_parser_context();
    let mctx = core.to_parser_module_context();
    let go = !cc.quot_depth().is_zero()
        && !cc.suppress_inside_quot()
        && crate::data::data::options::get_bool(
            mctx.options(),
            PARSE_QUOT_WITH_CURRENT_STAGE.get(),
            false,
        )
        && crate::env::environment::contains(mctx.env().clone(), decl_name.clone(), true);
    if !go {
        return super::types::run(&f, &c, s).into_obj();
    }
    super::types::with_reset_cache_fn(
        |c, s| {
            let core = c.to_parser_context_core().clone();
            let opts = core.to_parser_module_context().options().clone();
            let mctx = core.to_parser_module_context().clone().with_options(
                crate::data::data::options::set_bool(
                    opts,
                    INTERPRETER_PREFER_NATIVE.get().clone(),
                    false,
                ),
            );
            let core = core.with_to_parser_module_context(mctx);
            eval_parser_const(
                decl_name,
                LOption::some(f.into_obj()),
                ParserContext::mk(core),
                s,
            )
        },
        &c,
        s,
    )
    .into_obj()
}
