//! Lean/ResolveName.lean: reserved names, the aliases of `export`, and the pure global and
//! namespace resolution (`ResolveName.resolveGlobalName`, `ResolveName.resolveNamespace`). The
//! monadic front ends (`resolveGlobalConst*`, `ensureNonAmbiguous`, `unresolveNameGlobal`) and
//! `getRevAliases` (a fold in hash-map order, used by the pretty printer only) stay Lean's.

use crate::env::env_extension::{is_tagged, simple_state_ref};
use crate::env::environment::{contains, contains_off_branch, contains_on_branch};

use crate::data::data::name::{is_atomic, is_prefix_of};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{
    Inhabited, InhabitedApi, MacroScopesView, MacroScopesViewApi, Name, NameApi, NameView,
};
use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclView};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{
    EnvExtension, EnvExtensionApi, LeanEnvironment, PersistentEnvExtension,
    PersistentEnvExtensionApi,
};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};
use slean_rt::containers::SMapExt;

type LOption<T> = lean_types::Option<T>;
type AliasState = SMap<Name, List<Name>>;

/// `_root_` (closed term).
static ROOT_NAMESPACE: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("_root_")));
/// The `Inhabited` state of `aliasExtension`, built once (spec 002 FR16).
static ALIAS_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| AliasState::empty().into_obj());
/// The `Inhabited` state of `reservedNamePredicatesExt`: `#[]`.
static PREDICATES_DEFAULT: LeanLazy<Obj> =
    LeanLazy::new(|| LArray::<Obj>::from_vec(Vec::new()).into_obj());

/// `isReservedName env name`: one of the registered predicates holds.
#[lean_obj::lean_export("Lean.isReservedName", symbol = "lean_is_reserved_name", boxed)]
pub fn is_reserved_name(env: LeanEnvironment, n: Name) -> bool {
    reserved(&env, &n)
}
/// `reservedNamePredicatesExt.getState env`: the registered predicates.
fn reserved_name_predicates(env: &LeanEnvironment) -> Obj {
    let ext = EnvExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::resolve_name::RESERVED_NAME_PREDICATES_EXT
            .get()
            .as_obj(),
    );
    let mode = ext.async_mode().clone();
    crate::env::environment::env_state_ref(
        || PREDICATES_DEFAULT.get().clone(),
        ext,
        env,
        &mode,
        &Name::anonymous(),
    )
}
pub(crate) fn reserved(env: &LeanEnvironment, n: &Name) -> bool {
    let ps = reserved_name_predicates(env);
    LArray::<Obj>::cast_ref(&ps).iter().any(|p| {
        Closure::cast_ref(p)
            .apply2(env.clone().into_obj(), n.clone().into_obj())
            .unbox()
            == Some(1)
    })
}

/// Whether every registered reserved-name predicate is a builtin one
/// ([`register_builtin_reserved_name_predicate`]), whose reads are the environment's constants and
/// extension states, so that resolution answers may be memoized by scope.
fn builtin_predicates_only(env: &LeanEnvironment) -> bool {
    let ps = reserved_name_predicates(env);
    let ps = LArray::<Obj>::cast_ref(&ps);
    BUILTIN_ONLY.with(|c| {
        if let Some((arr, all)) = &*c.borrow() {
            if arr.ptr_eq(ps.as_obj()) {
                return *all;
            }
        }
        let builtin = BUILTIN_PREDICATES.lock().unwrap_or_else(|e| e.into_inner());
        let all = ps.iter().all(|p| match lean_obj::graph::node(p) {
            lean_obj::graph::Node::Closure {
                fun,
                arity: 2,
                fixed: [],
            } => builtin.contains(&fun),
            _ => false,
        });
        *c.borrow_mut() = Some((ps.as_obj().clone(), all));
        all
    })
}

/// The functions of the builtin reserved-name predicates' closures (Lean's own predicates, ported:
/// each answers from the environment's constants and extension states alone). A predicate
/// registered by a library is Lean code that may read anything, and turns the resolution memo off
/// while registered. Builtin or not, a predicate is called through Lean's registry (spec 006 FR13):
/// the borrowed forms once called in their place no longer paid (lean-bench core/ParserMacro,
/// Dec 16: 74.60 G instructions with them, 74.63 G without them or the memo).
static BUILTIN_PREDICATES: std::sync::Mutex<Vec<usize>> = std::sync::Mutex::new(Vec::new());

/// Marks `p`, a closure capturing nothing that is (or will be) passed to
/// `registerReservedNamePredicate`, as a builtin predicate ([`BUILTIN_PREDICATES`]).
pub fn register_builtin_reserved_name_predicate(p: &Obj) {
    if let lean_obj::graph::Node::Closure {
        fun,
        arity: 2,
        fixed: [],
    } = lean_obj::graph::node(p)
    {
        BUILTIN_PREDICATES
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(fun);
    }
}

thread_local! {
    /// Whether the predicate array last seen (kept alive here, so its address stays its own) holds
    /// builtin predicates only. The array is the one `reservedNamePredicatesRef` held at
    /// initialization, the same object for a whole run.
    static BUILTIN_ONLY: std::cell::RefCell<Option<(Obj, bool)>> =
        const { std::cell::RefCell::new(None) };
}

/// `addAliasEntry s e`: `e.2` joins the aliases of `e.1` unless already there.
#[lean_obj::lean_export("Lean.addAliasEntry")]
pub fn add_alias_entry(s: AliasState, e: Prod<Name, Name>) -> AliasState {
    let (a, target) = (e.fst(), e.snd());
    match s.find(a) {
        None => s
            .clone()
            .insert(a.clone(), List::from_vec(vec![target.clone()])),
        Some(es) if es.iter().any(|x| x == target) => s,
        Some(es) => {
            let es = List::cons(target.clone(), es.clone());
            s.insert(a.clone(), es)
        }
    }
}
fn alias_state(env: &LeanEnvironment) -> AliasState {
    let ext = crate::lean_globals::lean::resolve_name::ALIAS_EXTENSION.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    let inst = Inhabited::mk(ALIAS_DEFAULT.get().clone());
    AliasState::from_obj(simple_state_ref(inst, ext, env, &mode, &Name::anonymous()))
}
/// `getAliasState env`.
#[lean_obj::lean_export("Lean.getAliasState")]
pub fn get_alias_state(env: LeanEnvironment) -> AliasState {
    alias_state(&env)
}
fn is_protected(env: &LeanEnvironment, n: &Name) -> bool {
    let ext = crate::lean_globals::lean::modifiers::PROTECTED_EXT.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    is_tagged(ext, env.clone(), n.clone(), &mode)
}
fn aliases(env: &LeanEnvironment, a: &Name, skip_protected: bool) -> Vec<Name> {
    match alias_state(env).find(a) {
        None => Vec::new(),
        Some(es) => es
            .iter()
            .filter(|e| !skip_protected || !is_protected(env, e))
            .cloned()
            .collect(),
    }
}
/// `getAliases env a skipProtected`.
#[lean_obj::lean_export("Lean.getAliases", boxed)]
pub fn get_aliases(env: LeanEnvironment, a: &Name, skip_protected: bool) -> List<Name> {
    List::from_vec(aliases(&env, a, skip_protected))
}

// ----- Global name resolution -----

/// `containsDeclOrReserved env declName`, without blocking when it can.
fn contains_decl_or_reserved(env: &LeanEnvironment, n: &Name) -> bool {
    contains_on_branch(env, n) || reserved(env, n) || contains_off_branch(env, n)
}
/// `backward.privateInPublic`.
static PRIVATE_IN_PUBLIC: LeanLazy<Name> =
    LeanLazy::new(|| crate::data::vocab::closed::mk_name("backward.privateInPublic"));
fn resolve_private_name(env: &LeanEnvironment, opts: &Options, n: &Name) -> Option<Name> {
    if env.is_exporting()
        && !crate::data::data::options::get_bool(opts, PRIVATE_IN_PUBLIC.get(), false)
    {
        return None;
    }
    let prv = crate::core::modifiers::mk_private_name(env, n.clone());
    if contains_decl_or_reserved(env, &prv) {
        return Some(prv);
    }
    let header = crate::env::environment::header(env);
    if !header.is_module() {
        return None;
    }
    header.import_all_modules().iter().find_map(|i| {
        let c = crate::core::private_name::mk_private_name_core(
            i.to_import().module().clone(),
            n.clone(),
        );
        contains_decl_or_reserved(env, &c).then_some(c)
    })
}
fn resolve_qualified_name(
    env: &LeanEnvironment,
    opts: &Options,
    ns: &Name,
    id: &Name,
) -> Vec<Name> {
    let resolved = slean_init::core_data::init::prelude::name_append(ns.clone(), id.clone());
    let atomic = is_atomic(id);
    let mut ids = aliases(env, &resolved, atomic);
    if !atomic || !is_protected(env, &resolved) {
        if contains_decl_or_reserved(env, &resolved) {
            ids.insert(0, resolved);
        } else if let Some(prv) = resolve_private_name(env, opts, &resolved) {
            ids.insert(0, prv);
        }
    }
    ids
}
fn resolve_using_namespace(
    env: &LeanEnvironment,
    opts: &Options,
    id: &Name,
    ns: &Name,
) -> Vec<Name> {
    let mut ns = ns.clone();
    loop {
        let p = match ns.view() {
            NameView::Str { pre, .. } => pre.clone(),
            _ => return Vec::new(),
        };
        let r = resolve_qualified_name(env, opts, &ns, id);
        if !r.is_empty() {
            return r;
        }
        ns = p;
    }
}
fn resolve_exact(env: &LeanEnvironment, opts: &Options, id: &Name) -> Option<Name> {
    if is_atomic(id) {
        return None;
    }
    let resolved = slean_init::core_data::init::meta::defs::name_replace_prefix(
        id.clone(),
        ROOT_NAMESPACE.get(),
        &Name::anonymous(),
    );
    if contains_decl_or_reserved(env, &resolved) {
        Some(resolved)
    } else {
        resolve_private_name(env, opts, &resolved)
    }
}
/// `resolveOpenDecls env opts id openDecls resolvedIds`: `resolved` is Lean's list, front first.
fn resolve_open_decls(
    env: &LeanEnvironment,
    opts: &Options,
    id: &Name,
    decls: &List<OpenDecl>,
    mut resolved: Vec<Name>,
) -> Vec<Name> {
    for d in decls.iter() {
        match d.view() {
            OpenDeclView::Simple { ns, except } => {
                if !except.iter().any(|x| x == id) {
                    let mut new = resolve_qualified_name(env, opts, ns, id);
                    new.extend(resolved);
                    resolved = new;
                }
            }
            OpenDeclView::Explicit {
                id: opened,
                decl_name: target,
            } => {
                if opened == id {
                    resolved.insert(0, target.clone());
                } else if is_prefix_of(opened, id) {
                    let candidate = slean_init::core_data::init::meta::defs::name_replace_prefix(
                        id.clone(),
                        opened,
                        target,
                    );
                    if contains(env.clone(), candidate.clone(), true) {
                        resolved.insert(0, candidate);
                    }
                }
            }
            _ => {}
        }
    }
    resolved
}
/// `List.eraseDups`: first occurrences, in order.
fn erase_dups(v: Vec<Name>) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::with_capacity(v.len());
    for n in v {
        if !out.iter().any(|x| *x == n) {
            out.push(n);
        }
    }
    out
}
/// `ResolveName.resolveGlobalName env opts ns openDecls id`, through this thread's memo of the
/// scope's answers (see [`GlobalNameMemo`]).
#[lean_obj::lean_export("Lean.ResolveName.resolveGlobalName", boxed)]
pub fn resolve_global_name(
    env: LeanEnvironment,
    opts: &Options,
    ns: Name,
    open_decls: List<OpenDecl>,
    id: Name,
) -> List<Prod<Name, List<LString>>> {
    // A reserved-name predicate that is Lean code (registered by a library) may read any part of
    // the environment: every resolution runs.
    if !builtin_predicates_only(&env) {
        return resolve_global_name_uncached(env, opts, ns, open_decls, id);
    }
    // The lookups record what they read for the query engine (slean-record): while a frame
    // records, every resolution runs. Its answer is still the memo's (spec 031 FR101): an answer
    // built afresh at every resolution was kept by the elaborated terms and info trees holding it,
    // ~318 K objects (13 MiB) more in a recording lsp-proof-edit worker than in one that does not
    // record.
    let recorded = slean_record::active().then(|| {
        resolve_global_name_uncached(
            env.clone(),
            opts,
            ns.clone(),
            open_decls.clone(),
            id.clone(),
        )
    });
    // `backward.privateInPublic` is the only option read, and only while exporting.
    let private_in_public = env.is_exporting()
        && crate::data::data::options::get_bool(opts, PRIVATE_IN_PUBLIC.get(), false);
    let key = NameKey(id);
    let hit = with_global_name_memo(|m| {
        let i = match m
            .iter()
            .position(|memo| memo.answers_for(&env, &ns, &open_decls, private_in_public))
        {
            Some(i) => i,
            None => {
                if m.len() == GLOBAL_NAME_MEMO_SCOPES {
                    m.pop();
                }
                m.insert(
                    0,
                    GlobalNameMemo::new(&env, &ns, &open_decls, private_in_public),
                );
                return None;
            }
        };
        // Most recently used first.
        let memo = m.remove(i);
        let r = memo.answers.get(&key).cloned();
        m.insert(0, memo);
        r
    });
    if let Some(r) = hit {
        return r;
    }
    // Computed outside the memo's borrow: a registered reserved-name predicate is arbitrary code.
    let r = match recorded {
        Some(r) => r,
        None => resolve_global_name_uncached(
            env.clone(),
            opts,
            ns.clone(),
            open_decls.clone(),
            key.0.clone(),
        ),
    };
    with_global_name_memo(|m| {
        if let Some(memo) = m
            .iter_mut()
            .find(|memo| memo.answers_for(&env, &ns, &open_decls, private_in_public))
        {
            if memo.answers.len() >= GLOBAL_NAME_MEMO_CAPACITY {
                memo.answers.clear();
            }
            memo.answers.insert(key, r.clone());
        }
    });
    r
}

/// `resolveGlobalName`'s answers in one scope, by identifier. The answer is a function of the
/// environment's constants, extension states and header (its `base`, `serverBaseExts`, `checked`
/// and `asyncConstsMap`), whether it is exporting, the namespace, the open declarations and
/// `backward.privateInPublic`: the scope. Lean 4.36's `resolveLocalName` resolves each prefix of
/// every identifier globally, and each resolution builds and looks up one candidate name per
/// enclosing namespace, open declaration and projection split, and as many private names again,
/// one per `import all` module: cedar-spec's `Cedar.Thm.Ext.Datetime.Lemmas` (22 `import all`s)
/// spent most of its time there, in Lean as in slean, resolving the same identifiers again.
/// The environment's other fields (its synthesis cache, change log, generations) change far more
/// often and are not read, by the resolution or by the builtin reserved-name predicates (the
/// memo answers only while they are the only ones). The memo holds the objects it compares by address, so no address is
/// reused while it answers for them, and a shared object is never updated in place: a hit
/// answers exactly what the resolution answers.
struct GlobalNameMemo {
    base: Obj,
    server_base_exts: Obj,
    checked: Obj,
    async_consts: Obj,
    exporting: bool,
    ns: Name,
    open_decls: List<OpenDecl>,
    private_in_public: bool,
    answers: std::collections::HashMap<NameKey, List<Prod<Name, List<LString>>>>,
}

impl GlobalNameMemo {
    fn new(env: &LeanEnvironment, ns: &Name, open_decls: &List<OpenDecl>, pip: bool) -> Self {
        GlobalNameMemo {
            base: env.base().as_obj().clone(),
            server_base_exts: env.server_base_exts().as_obj().clone(),
            checked: env.checked().as_obj().clone(),
            async_consts: env.async_consts_map().as_obj().clone(),
            exporting: env.is_exporting(),
            ns: ns.clone(),
            open_decls: open_decls.clone(),
            private_in_public: pip,
            answers: std::collections::HashMap::new(),
        }
    }

    fn answers_for(
        &self,
        env: &LeanEnvironment,
        ns: &Name,
        open_decls: &List<OpenDecl>,
        pip: bool,
    ) -> bool {
        self.base.ptr_eq(env.base().as_obj())
            && self.async_consts.ptr_eq(env.async_consts_map().as_obj())
            && self.checked.ptr_eq(env.checked().as_obj())
            && self
                .server_base_exts
                .ptr_eq(env.server_base_exts().as_obj())
            && self.exporting == env.is_exporting()
            && self.private_in_public == pip
            && self.open_decls.as_obj().ptr_eq(open_decls.as_obj())
            && self.ns == *ns
    }
}

/// Scopes kept per thread, most recently used first: name resolution alternates between a few
/// (the elaborated declaration's and its auxiliary environments, nested namespaces).
const GLOBAL_NAME_MEMO_SCOPES: usize = 4;
/// Answers kept per scope before it starts over (each a few names).
const GLOBAL_NAME_MEMO_CAPACITY: usize = 4096;

thread_local! {
    /// A [`Kept`](slean_rt::containers::regions::Kept) (spec 003 FR17): `Environment.freeRegions`
    /// (leanchecker) unmaps the imports this memo's objects may point into, and releasing one
    /// then, at the thread's exit or when a scope or its answers are dropped, read freed memory.
    static GLOBAL_NAME_MEMO: std::cell::RefCell<slean_rt::containers::regions::Kept<Vec<GlobalNameMemo>>> =
        const { std::cell::RefCell::new(slean_rt::containers::regions::Kept::empty()) };
}

/// `f` on this thread's memo: a fresh one when none is kept yet or regions were unmapped since
/// (the stale one is forgotten, never released).
fn with_global_name_memo<R>(f: impl FnOnce(&mut Vec<GlobalNameMemo>) -> R) -> R {
    static IDLE: std::sync::Once = std::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release_global_name_memo));
    GLOBAL_NAME_MEMO.with(|m| {
        let mut kept = m.borrow_mut();
        if kept.get_mut().is_none() {
            drop(kept.replace(Vec::new()));
        }
        f(kept.get_mut().expect("a memo is kept"))
    })
}

/// spec 010 FR24: releases this thread's memo, whose scopes hold the environments they answer for,
/// as a task manager worker goes idle: an idle worker otherwise kept the environments of the last
/// scopes it resolved names in (each session of a `lake build` worker left its module's, spec 044
/// OQ2).
fn release_global_name_memo() {
    let old = GLOBAL_NAME_MEMO
        .try_with(|m| m.try_borrow_mut().ok().map(|mut m| m.take()))
        .ok()
        .flatten();
    // released outside the borrow (`take` forgot a stale memo)
    drop(old);
}

/// A name as a hash-map key: `Name.hash` and `Name.beq`.
struct NameKey(Name);
impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(slean_rt::containers::name::hash_of(self.0.as_obj()));
    }
}
impl PartialEq for NameKey {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl Eq for NameKey {}

/// `ResolveName.resolveGlobalName env opts ns openDecls id`, computed.
fn resolve_global_name_uncached(
    env: LeanEnvironment,
    opts: &Options,
    ns: Name,
    open_decls: List<OpenDecl>,
    id: Name,
) -> List<Prod<Name, List<LString>>> {
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(id);
    let cur = view.name().clone();
    resolve_global_name_loop(env, opts, ns, open_decls, &view, cur, Vec::new())
}
/// `resolveGlobalName`'s `loop id projs`: `id` qualified by the namespaces, the open
/// declarations and the aliases, else its last component a projection and its prefix tried.
fn resolve_global_name_loop(
    env: LeanEnvironment,
    opts: &Options,
    ns: Name,
    open_decls: List<OpenDecl>,
    view: &MacroScopesView,
    cur: Name,
    projs: Vec<LString>,
) -> List<Prod<Name, List<LString>>> {
    let opts = opts.clone();
    let mut cur = cur;
    let mut projs = projs;
    loop {
        let (p, s) = match cur.view() {
            NameView::Str { pre, str } => (pre.clone(), str.clone()),
            _ => return List::nil(),
        };
        let id = slean_init::core_data::init::prelude::macro_scopes_view_review(
            view.clone().with_name(cur.clone()),
        );
        let pair = |ids: Vec<Name>, projs: &Vec<LString>| {
            let ps = List::from_vec(projs.clone());
            List::from_vec(
                erase_dups(ids)
                    .into_iter()
                    .map(|i| Prod::new(i, ps.clone()))
                    .collect(),
            )
        };
        let r = resolve_using_namespace(&env, &opts, &id, &ns);
        if !r.is_empty() {
            return pair(r, &projs);
        }
        if let Some(new_id) = resolve_exact(&env, &opts, &id) {
            return List::from_vec(vec![Prod::new(new_id, List::from_vec(projs.clone()))]);
        }
        let mut ids = if contains_decl_or_reserved(&env, &id) {
            vec![id.clone()]
        } else {
            Vec::new()
        };
        if let Some(prv) = resolve_private_name(&env, &opts, &id) {
            ids.insert(0, prv);
        }
        let ids = resolve_open_decls(&env, &opts, &id, &open_decls, ids);
        let mut all = aliases(&env, &id, is_atomic(&id));
        all.extend(ids);
        if !all.is_empty() {
            return pair(all, &projs);
        }
        projs.insert(0, s);
        cur = p;
    }
}

// ----- Namespace resolution -----

fn is_namespace(env: &LeanEnvironment, n: &Name) -> bool {
    crate::env::namespace::is_namespace_ref(env, n)
}
fn using_scope(env: &LeanEnvironment, n: &Name, ns: &Name) -> Option<Name> {
    let mut ns = ns.clone();
    loop {
        match ns.view() {
            NameView::Str { pre, .. } => {
                let c = slean_init::core_data::init::prelude::name_append(ns.clone(), n.clone());
                if is_namespace(env, &c) {
                    return Some(c);
                }
                ns = pre.clone();
            }
            NameView::Anonymous => {
                let n = slean_init::core_data::init::meta::defs::name_replace_prefix(
                    n.clone(),
                    ROOT_NAMESPACE.get(),
                    &Name::anonymous(),
                );
                return is_namespace(env, &n).then_some(n);
            }
            // `unreachable!` on a numeric component (Lean/ResolveName.lean:230): its panic,
            // returning `default` (`none`).
            _ => {
                return crate::data::panic::panic_with_pos(
                    LOption::<Name>::none(),
                    "Lean.ResolveName",
                    "Lean.ResolveName.resolveNamespaceUsingScope?",
                    230,
                    9,
                    "unreachable code has been reached",
                )
                .get()
                .cloned();
            }
        }
    }
}
/// `ResolveName.resolveNamespaceUsingScope? env n ns`.
#[lean_obj::lean_export("Lean.ResolveName.resolveNamespaceUsingScope?")]
pub fn resolve_namespace_using_scope_q(env: LeanEnvironment, n: Name, ns: Name) -> LOption<Name> {
    LOption::from_option(using_scope(&env, &n, &ns))
}
fn using_open_decls(env: &LeanEnvironment, n: &Name, decls: &List<OpenDecl>) -> Vec<Name> {
    decls
        .iter()
        .filter_map(|d| match d.view() {
            OpenDeclView::Simple { ns, except } => {
                let c = slean_init::core_data::init::prelude::name_append(ns.clone(), n.clone());
                (is_namespace(env, &c) && !except.iter().any(|x| x == n)).then_some(c)
            }
            _ => None,
        })
        .collect()
}
/// `ResolveName.resolveNamespaceUsingOpenDecls env n openDecls`.
#[lean_obj::lean_export("Lean.ResolveName.resolveNamespaceUsingOpenDecls")]
pub fn resolve_namespace_using_open_decls(
    env: LeanEnvironment,
    n: Name,
    decls: List<OpenDecl>,
) -> List<Name> {
    List::from_vec(using_open_decls(&env, &n, &decls))
}
/// `ResolveName.resolveNamespace env ns openDecls id`.
#[lean_obj::lean_export("Lean.ResolveName.resolveNamespace")]
pub fn resolve_namespace(
    env: LeanEnvironment,
    ns: Name,
    decls: List<OpenDecl>,
    id: Name,
) -> List<Name> {
    let mut v: Vec<Name> = using_scope(&env, &id, &ns).into_iter().collect();
    v.extend(using_open_decls(&env, &id, &decls));
    List::from_vec(v)
}

/// `getRevAliases env e`: the aliases whose targets contain `e`, folded over the alias state as
/// `SMap.fold` does (the stage-1 hash map, then the stage-2 persistent map), each consed in front.
#[lean_obj::lean_export("Lean.getRevAliases")]
pub fn get_rev_aliases(env: LeanEnvironment, e: Name) -> List<Name> {
    let e = &e;
    use lean_types::lean::data::s_map::SMapApi;
    use slean_rt::containers::{HashMapExt, PersistentHashMapExt};
    type Map2 = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, List<Name>>;
    let st = alias_state(&env);
    let step = |acc: List<Name>, a: &Name, es: &List<Name>| {
        if es
            .iter()
            .any(|x| lean_types::externs::init::prelude::name_beq(x, e))
        {
            List::cons(a.clone(), acc)
        } else {
            acc
        }
    };
    let acc = st.map1().fold(List::nil(), step);
    Map2::cast_ref(st.map2()).foldl(acc, step)
}

/// `registerReservedNamePredicate p`: appended to `reservedNamePredicatesRef`, only during
/// initialization (otherwise an IO error). From v4.37 Lean also files each predicate with a filter
/// on the name's last component (`isCandidate`) in its private `reservedNamePredsRef`, which name
/// resolution reads: this registration goes through v4.37's own function with a filter every
/// component passes, so `p` alone decides as before. A port of a v4.37 registration passes its
/// filter to `register_reserved_name_predicate_with`.
#[lean_obj::lean_export("Lean.registerReservedNamePredicate", io, boxed, types(ret = "()"))]
pub fn register_reserved_name_predicate(
    p: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    #[allow(unreachable_code)]
    if !crate::data::util::importing_flag::initializing() {
        use lean_types::init::system::io_error::{Error, ErrorApi as _};
        let _ = p;
        return Err(Error::user_error(lean_obj::LString::new(
            "failed to register reserved name suffix predicate, this operation can only be performed during initialization",
        )));
    }
    let r = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::resolve_name::RESERVED_NAME_PREDICATES_REF
            .get()
            .clone(),
    )
    .expect("reservedNamePredicatesRef: an IO.Ref");
    let ps = lean_obj::LArray::<Obj>::from_obj(r.get());
    r.set(ps.push(p).into_obj());
    Ok(Obj::boxed(0))
}

/// `addAlias env a e`: `aliasExtension.addEntry env (a, e)` (its async mode, no declaration, no
/// write log).
#[lean_obj::lean_export("Lean.addAlias")]
pub fn add_alias(env: LeanEnvironment, a: Name, e: Name) -> LeanEnvironment {
    let _ = ();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::resolve_name::ALIAS_EXTENSION.get(),
    );
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::environment::add_entry(
        ext.clone(),
        env,
        lean_types::Prod::new(a, e).into_obj(),
        &mode,
        Name::anonymous(),
    )
}

/// The compiled entries of the private helpers above (Lean/ResolveName.lean).
pub mod exports {
    use super::*;
    use lean_types::lean::local_context::LocalDecl;

    /// `containsDeclOrReserved env declName`.
    #[lean_obj::lean_export(
        "_private.Lean.ResolveName.0.Lean.ResolveName.containsDeclOrReserved",
        boxed
    )]
    pub fn contains_decl_or_reserved_e(env: LeanEnvironment, n: Name) -> bool {
        contains_decl_or_reserved(&env, &n)
    }
    /// `resolvePrivateName env opts declName`.
    #[lean_obj::lean_export(
        "_private.Lean.ResolveName.0.Lean.ResolveName.resolvePrivateName",
        boxed
    )]
    pub fn resolve_private_name_e(
        env: LeanEnvironment,
        opts: &Options,
        n: Name,
    ) -> lean_types::Option<Name> {
        lean_types::Option::from_option(resolve_private_name(&env, opts, &n))
    }
    /// `resolveQualifiedName env opts ns id`.
    #[lean_obj::lean_export(
        "_private.Lean.ResolveName.0.Lean.ResolveName.resolveQualifiedName",
        boxed
    )]
    pub fn resolve_qualified_name_e(
        env: LeanEnvironment,
        opts: &Options,
        ns: Name,
        id: Name,
    ) -> List<Name> {
        List::from_vec(resolve_qualified_name(&env, opts, &ns, &id))
    }
    /// `resolveUsingNamespace env opts id ns`.
    #[lean_obj::lean_export(
        "_private.Lean.ResolveName.0.Lean.ResolveName.resolveUsingNamespace",
        boxed
    )]
    pub fn resolve_using_namespace_e(
        env: LeanEnvironment,
        opts: &Options,
        id: Name,
        ns: Name,
    ) -> List<Name> {
        List::from_vec(resolve_using_namespace(&env, opts, &id, &ns))
    }
    /// `resolveExact env opts id`.
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.ResolveName.resolveExact", boxed)]
    pub fn resolve_exact_e(
        env: LeanEnvironment,
        opts: &Options,
        id: Name,
    ) -> lean_types::Option<Name> {
        lean_types::Option::from_option(resolve_exact(&env, opts, &id))
    }
    /// `resolveOpenDecls env opts id openDecls resolvedIds`.
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.ResolveName.resolveOpenDecls", boxed)]
    pub fn resolve_open_decls_e(
        env: LeanEnvironment,
        opts: &Options,
        id: Name,
        decls: List<OpenDecl>,
        resolved: List<Name>,
    ) -> List<Name> {
        let resolved: Vec<Name> = resolved.iter().cloned().collect();
        List::from_vec(resolve_open_decls(&env, opts, &id, &decls, resolved))
    }
    /// `resolveGlobalName.loop env opts ns openDecls extractionResult id projs`.
    #[lean_obj::lean_export(
        "_private.Lean.ResolveName.0.Lean.ResolveName.resolveGlobalName.loop",
        boxed
    )]
    pub fn resolve_global_name_loop_e(
        env: LeanEnvironment,
        opts: &Options,
        ns: Name,
        open_decls: List<OpenDecl>,
        view: &MacroScopesView,
        id: Name,
        projs: List<LString>,
    ) -> List<Prod<Name, List<LString>>> {
        let projs: Vec<LString> = projs.iter().cloned().collect();
        resolve_global_name_loop(env, opts, ns, open_decls, view, id, projs)
    }
    /// `resolveLocalName`'s `matchAuxRecDecl?.go ns`: `localDecl` when `ns` or one of its prefixes
    /// qualifies the given name to the full declaration name.
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.resolveLocalName.go", boxed)]
    pub fn resolve_local_name_go(
        local_decl: LocalDecl,
        given: MacroScopesView,
        full_decl_name: &Name,
        ns: Name,
    ) -> lean_types::Option<LocalDecl> {
        let mut ns = ns;
        loop {
            let name =
                slean_init::core_data::init::prelude::name_append(ns.clone(), given.name().clone());
            if slean_init::core_data::init::prelude::macro_scopes_view_review(
                given.clone().with_name(name),
            ) == *full_decl_name
            {
                return lean_types::Option::from_option(Some(local_decl));
            }
            match ns.view() {
                NameView::Str { pre, .. } => {
                    let pre = pre.clone();
                    ns = pre;
                }
                _ => return lean_types::Option::from_option(None),
            }
        }
    }
}

/// `throwReservedNameNotAvailable` and `ensureReservedNameAvailable` (over the caller's
/// dictionaries), as the compiled code builds them.
pub mod reserved {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::exception::MonadError;
    use lean_types::lean::message::{MessageData, MessageDataApi};

    lean_obj::import! {
        pap fn ensure_lam_0_pap(reserved: Obj, pure: Obj, inst_monad: Obj, inst_error: Obj, decl: Obj) -> Closure = "l_Lean_ensureReservedNameAvailable___redArg___lam__0" / 6;
    }

    fn text(s: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
    }

    /// `throwReservedNameNotAvailable`'s message.
    pub fn reserved_name_not_available_msg(decl_name: Name, reserved_name: Name) -> MessageData {
        let of_const = crate::data::vocab::message_format::of_const_name_port;
        let m = MessageData::compose(text("failed to declare `"), of_const(decl_name, false));
        let m = MessageData::compose(m, text("` because `"));
        let m = MessageData::compose(m, of_const(reserved_name, true));
        MessageData::compose(m, text("` has already been declared"))
    }

    /// `throwReservedNameNotAvailable declName reservedName`.
    #[lean_obj::lean_export("Lean.throwReservedNameNotAvailable", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn throw_reserved_name_not_available(
        inst_monad: Monad<Obj>,
        inst_error: MonadError<Obj>,
        decl_name: Name,
        reserved_name: Name,
    ) -> Obj {
        let m = reserved_name_not_available_msg(decl_name, reserved_name);
        crate::env::exception::throw_error(inst_monad, inst_error, m)
    }

    /// `ensureReservedNameAvailable declName suffix`: throws when `declName ++ suffix` exists.
    #[lean_obj::lean_export("Lean.ensureReservedNameAvailable", erased = [0], red_arg(x1, x2, x3, x4, x5))]
    pub fn ensure_reserved_name_available(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        decl_name: Name,
        suffix: LString,
    ) -> Obj {
        let reserved = Name::str(decl_name.clone(), suffix);
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        let k = ensure_lam_0_pap(
            reserved.into_obj(),
            pure,
            inst_monad.clone().into_obj(),
            inst_error.into_obj(),
            decl_name.into_obj(),
        );
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_env.get_env().clone(),
            k.into_obj(),
        )
    }

    /// `ensureReservedNameAvailable`'s continuation over the environment.
    #[lean_obj::lean_export("Lean.ensureReservedNameAvailable._redArg._lam_0")]
    pub fn ensure_lam_0(
        reserved: Obj,
        pure: Obj,
        inst_monad: Obj,
        inst_error: Obj,
        decl_name: Obj,
        env: Obj,
    ) -> Obj {
        let reserved = Name::from_obj(reserved);
        if contains(LeanEnvironment::from_obj(env), reserved.clone(), true) {
            throw_reserved_name_not_available(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_error),
                Name::from_obj(decl_name),
                reserved,
            )
        } else {
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), Obj::boxed(0))
        }
    }
}

/// `resolveNamespaceCore`, `resolveNamespace` and `resolveUniqueNamespace` (Lean/ResolveName.lean,
/// over the caller's dictionaries), as the compiled code builds them: each continuation is a
/// closure of its compiled lambda, exported from here.
pub mod namespaces {
    use super::*;
    use lean_types::ListApi;
    use lean_types::init::prelude::{
        ApplicativeApi, BindApi, Monad, MonadApi, MonadRefApi, PreresolvedView, PureApi, Syntax,
        SyntaxView,
    };
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::exception::{MonadError, MonadErrorApi};
    use lean_types::lean::message::MessageData;
    use lean_types::lean::resolve_name::MonadResolveName;

    lean_obj::import! {
        pap fn core_lam_0_pap(pure: Obj, x: Obj) -> Closure = "l_Lean_resolveNamespaceCore___redArg___lam__0" / 3;
        pap fn core_lam_1_pap(env: Obj, ns: Obj, id: Obj, allow_empty: Obj, pure: Obj, inst_monad: Obj, inst_error: Obj, bind: Obj) -> Closure = "l_Lean_resolveNamespaceCore___redArg___lam__1___boxed" / 9;
        pap fn core_lam_2_pap(env: Obj, id: Obj, allow_empty: Obj, pure: Obj, inst_monad: Obj, inst_error: Obj, bind: Obj, get_open_decls: Obj) -> Closure = "l_Lean_resolveNamespaceCore___redArg___lam__2___boxed" / 9;
        pap fn core_lam_3_pap(inst_res: Obj, id: Obj, allow_empty: Obj, pure: Obj, inst_monad: Obj, inst_error: Obj, bind: Obj) -> Closure = "l_Lean_resolveNamespaceCore___redArg___lam__3___boxed" / 8;
        pap fn ns_lam_0_pap() -> Closure = "l_Lean_resolveNamespace___redArg___lam__0" / 1;
        pap fn ns_lam_1_pap(stx: Obj, with_ref: Obj, r: Obj) -> Closure = "l_Lean_resolveNamespace___redArg___lam__1___boxed" / 4;
        pap fn unique_lam_0_pap(stx: Obj, to_str: Obj, inst_monad: Obj, inst_error: Obj, pure: Obj) -> Closure = "l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed" / 6;
        pap fn name_to_string_pap() -> Closure = "l_Lean_Name_instToString___lam__0" / 1;
    }

    /// `resolveNamespace._closed_0`: `fun | .namespace ns => some ns | _ => none`.
    static NAMESPACE_OF: LeanLazy<Obj> = LeanLazy::new(|| ns_lam_0_pap().into_obj());
    /// `resolveUniqueNamespace._closed_0`: `Name`'s `ToString` function.
    static NAME_TO_STRING: LeanLazy<Obj> = LeanLazy::new(|| name_to_string_pap().into_obj());

    fn pure_of(inst: &Monad<Obj>) -> Obj {
        inst.to_applicative().to_pure().pure().clone()
    }
    fn bind_of(inst: &Monad<Obj>) -> Obj {
        inst.to_bind().bind().clone()
    }
    fn bind(bind: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(bind).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
    fn pure(pure: &Obj, x: Obj) -> Obj {
        Closure::cast_ref(pure).apply2(Obj::boxed(0), x)
    }
    fn text_msg(s: String) -> MessageData {
        crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(LString::new(&s)),
        )
    }
    fn name_str(n: Name) -> String {
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
            .as_str()
            .to_string()
    }

    /// `resolveNamespaceCore id allowEmpty`.
    #[lean_obj::lean_export("Lean.resolveNamespaceCore", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed)]
    pub fn resolve_namespace_core(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        id: Name,
        allow_empty: bool,
    ) -> Obj {
        let b = bind_of(&inst_monad);
        let k = core_lam_3_pap(
            inst_res.into_obj(),
            id.into_obj(),
            Obj::boxed(allow_empty as usize),
            pure_of(&inst_monad),
            inst_monad.into_obj(),
            inst_error.into_obj(),
            b.clone(),
        );
        bind(&b, inst_env.get_env().clone(), k)
    }

    /// `resolveNamespace stx`: the identifier's preresolved namespaces, else
    /// `resolveNamespaceCore` at the identifier.
    #[lean_obj::lean_export("Lean.resolveNamespace", erased = [0], red_arg(x1, x2, x3, x4, x5))]
    pub fn resolve_namespace_m(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        stx: lean_types::init::prelude::TSyntax,
    ) -> Obj {
        let stx = Syntax::from_obj(stx.into_obj());
        let SyntaxView::Ident {
            val, preresolved, ..
        } = stx.view()
        else {
            let msg = EXPECTED_IDENT.get().clone();
            return crate::env::exception::throw_error_at(inst_monad, inst_error, stx, msg);
        };
        let f = Closure::cast_ref(NAMESPACE_OF.get());
        let nss: Vec<Name> = preresolved
            .iter()
            .filter_map(|p| {
                LOption::<Name>::from_obj(f.apply1(p.clone().into_obj()))
                    .get()
                    .cloned()
            })
            .collect();
        if !nss.is_empty() {
            return pure(&pure_of(&inst_monad), List::from_vec(nss).into_obj());
        }
        let val = val.clone();
        let mref = inst_error.to_monad_ref().clone();
        let b = bind_of(&inst_monad);
        let r = resolve_namespace_core(inst_monad, inst_res, inst_env, inst_error, val, false);
        let k = ns_lam_1_pap(stx.into_obj(), mref.with_ref().clone(), r);
        bind(&b, mref.get_ref().clone(), k)
    }

    /// `resolveNamespace._closed_4`: `m!"expected identifier"`.
    static EXPECTED_IDENT: LeanLazy<MessageData> =
        LeanLazy::new(|| text_msg("expected identifier".to_string()));

    /// `resolveUniqueNamespace stx`: the one namespace `stx` resolves to.
    #[lean_obj::lean_export("Lean.resolveUniqueNamespace", erased = [0], red_arg(x1, x2, x3, x4, x5))]
    pub fn resolve_unique_namespace(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        stx: lean_types::init::prelude::TSyntax,
    ) -> Obj {
        let b = bind_of(&inst_monad);
        let p = pure_of(&inst_monad);
        let r = resolve_namespace_m(
            inst_monad.clone(),
            inst_res,
            inst_env,
            inst_error.clone(),
            stx.clone(),
        );
        let k = unique_lam_0_pap(
            stx.into_obj(),
            NAME_TO_STRING.get().clone(),
            inst_monad.into_obj(),
            inst_error.into_obj(),
            p,
        );
        bind(&b, r, k)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun _ => pure x`.
        #[lean_obj::lean_export("Lean.resolveNamespaceCore._redArg._lam_0")]
        pub fn core_lam_0(p: Obj, x: Obj, _unit: Obj) -> Obj {
            pure(&p, x)
        }
        /// `resolveNamespaceCore`'s last step: the namespaces, or "unknown namespace" when there
        /// are none and `allowEmpty` is false.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveNamespaceCore._redArg._lam_1", boxed)]
        pub fn core_lam_1(
            env: Obj,
            ns: Obj,
            id: Obj,
            allow_empty: u8,
            p: Obj,
            inst_monad: Obj,
            inst_error: Obj,
            b: Obj,
            open_decls: Obj,
        ) -> Obj {
            let id = Name::from_obj(id);
            let r = super::super::resolve_namespace(
                LeanEnvironment::from_obj(env),
                Name::from_obj(ns),
                List::from_obj(open_decls),
                id.clone(),
            );
            if allow_empty != 0 || r.iter().next().is_some() {
                return pure(&p, r.into_obj());
            }
            let k = core_lam_0_pap(p, r.into_obj());
            let msg = text_msg(format!("unknown namespace `{}`", name_str(id)));
            let t = crate::env::exception::throw_error(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_error),
                msg,
            );
            bind(&b, t, k)
        }
        /// `resolveNamespaceCore`: `getOpenDecls >>= …`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveNamespaceCore._redArg._lam_2", boxed)]
        pub fn core_lam_2(
            env: Obj,
            id: Obj,
            allow_empty: u8,
            p: Obj,
            inst_monad: Obj,
            inst_error: Obj,
            b: Obj,
            get_open_decls: Obj,
            ns: Obj,
        ) -> Obj {
            let k = core_lam_1_pap(
                env,
                ns,
                id,
                Obj::boxed(allow_empty as usize),
                p,
                inst_monad,
                inst_error,
                b.clone(),
            );
            bind(&b, get_open_decls, k)
        }
        /// `resolveNamespaceCore`: `getCurrNamespace >>= …`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveNamespaceCore._redArg._lam_3", boxed)]
        pub fn core_lam_3(
            inst_res: Obj,
            id: Obj,
            allow_empty: u8,
            p: Obj,
            inst_monad: Obj,
            inst_error: Obj,
            b: Obj,
            env: Obj,
        ) -> Obj {
            use lean_types::lean::resolve_name::MonadResolveNameApi;
            let inst_res = MonadResolveName::<Obj>::from_obj(inst_res);
            let k = core_lam_2_pap(
                env,
                id,
                Obj::boxed(allow_empty as usize),
                p,
                inst_monad,
                inst_error,
                b.clone(),
                inst_res.get_open_decls().clone(),
            );
            bind(&b, inst_res.get_curr_namespace().clone(), k)
        }
        /// `fun | .namespace ns => some ns | _ => none`.
        #[lean_obj::lean_export("Lean.resolveNamespace._redArg._lam_0")]
        pub fn ns_lam_0(p: Obj) -> Obj {
            use lean_types::init::prelude::Preresolved;
            match Preresolved::cast_ref(&p).view() {
                PreresolvedView::Namespace { ns } => LOption::some(ns.clone()).into_obj(),
                _ => LOption::<Name>::none().into_obj(),
            }
        }
        /// `withRef (replaceRef stx ref) r`.
        #[lean_obj::lean_export("Lean.resolveNamespace._redArg._lam_1", boxed)]
        pub fn ns_lam_1(stx: &Obj, with_ref: Obj, r: Obj, ref_: &Obj) -> Obj {
            let r2 = slean_init::core_data::init::prelude::replace_ref(
                Syntax::cast_ref(stx),
                Syntax::cast_ref(ref_),
            );
            Closure::cast_ref(&with_ref).apply3(Obj::boxed(0), r2.into_obj(), r)
        }
        /// `resolveUniqueNamespace`'s check: one namespace, else "ambiguous namespace".
        #[lean_obj::lean_export("Lean.resolveUniqueNamespace._redArg._lam_0", boxed)]
        pub fn unique_lam_0(
            stx: &Obj,
            _to_str: Obj,
            inst_monad: Obj,
            inst_error: Obj,
            p: Obj,
            nss: Obj,
        ) -> Obj {
            let nss = List::<Name>::from_obj(nss);
            if nss.len() == 1 {
                return pure(&p, nss.iter().next().expect("one").clone().into_obj());
            }
            let id = slean_init::core_data::init::meta::defs::tsyntax_get_id(
                lean_types::init::prelude::TSyntax::cast_ref(stx),
            );
            let items: Vec<String> = nss.iter().map(|n| name_str(n.clone())).collect();
            let msg = text_msg(format!(
                "ambiguous namespace `{}`, possible interpretations: `[{}]`",
                name_str(id),
                items.join(", ")
            ));
            crate::env::exception::throw_error(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_error),
                msg,
            )
        }
    }
}

/// `checkPrivateInPublic` and the monadic `resolveGlobalName` (Lean/ResolveName.lean, over the
/// caller's dictionaries), as the compiled code builds them: each continuation is a closure of
/// its compiled lambda, exported from here.
pub mod global {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::data::options::MonadOptions;
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::message::MessageData;

    lean_obj::global! {
        /// `KVMap.instValueBool`.
        pub static INST_VALUE_BOOL: Obj = "l_Lean_KVMap_instValueBool";
        /// `ResolveName.backward.privateInPublic.warn`.
        pub static PRIVATE_IN_PUBLIC_WARN: Obj = "l_Lean_ResolveName_backward_privateInPublic_warn";
    }
    lean_obj::import! {
        fn option_get_m(inst_monad: Obj, inst_opts: Obj, inst_val: Obj, opt: Obj) -> Obj = "l_Lean_Option_getM___redArg";
        pap fn check_lam_0_pap(env: Obj, pure: Obj, id: Obj, inst_monad: Obj, inst_log: Obj, inst_ctx: Obj, inst_opts: Obj) -> Closure = "l_Lean_checkPrivateInPublic___redArg___lam__0___boxed" / 8;
        pap fn check_lam_1_pap(pure: Obj, id: Obj, inst_monad: Obj, inst_log: Obj, inst_ctx: Obj, inst_opts: Obj, inst_val: Obj, bind: Obj) -> Closure = "l_Lean_checkPrivateInPublic___redArg___lam__1" / 9;
        pap fn rgn_lam_0_pap() -> Closure = "l_Lean_resolveGlobalName___redArg___lam__0___boxed" / 1;
        pap fn rgn_lam_1_pap(pure: Obj, res: Obj) -> Closure = "l_Lean_resolveGlobalName___redArg___lam__1" / 3;
        pap fn rgn_lam_2_pap(enable_log: Obj, pure: Obj, res: Obj, pred: Obj, inst_monad: Obj, inst_env: Obj, inst_opts: Obj, inst_log: Obj, inst_ctx: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_resolveGlobalName___redArg___lam__2___boxed" / 12;
        pap fn rgn_lam_3_pap(env: Obj, opts: Obj, ns: Obj, id: Obj, pure: Obj, enable_log: Obj, pred: Obj, inst_monad: Obj, inst_env: Obj, inst_opts: Obj, inst_log: Obj, inst_ctx: Obj, bind: Obj, get_env: Obj) -> Closure = "l_Lean_resolveGlobalName___redArg___lam__3___boxed" / 15;
        pap fn rgn_lam_4_pap(env: Obj, opts: Obj, id: Obj, pure: Obj, enable_log: Obj, pred: Obj, inst_monad: Obj, inst_env: Obj, inst_opts: Obj, inst_log: Obj, inst_ctx: Obj, bind: Obj, get_env: Obj, get_open_decls: Obj) -> Closure = "l_Lean_resolveGlobalName___redArg___lam__4___boxed" / 15;
        pap fn rgn_lam_5_pap(inst_res: Obj, env: Obj, id: Obj, pure: Obj, enable_log: Obj, pred: Obj, inst_monad: Obj, inst_env: Obj, inst_opts: Obj, inst_log: Obj, inst_ctx: Obj, bind: Obj, get_env: Obj) -> Closure = "l_Lean_resolveGlobalName___redArg___lam__5___boxed" / 14;
        pap fn rgn_lam_6_pap(inst_res: Obj, id: Obj, pure: Obj, enable_log: Obj, pred: Obj, inst_monad: Obj, inst_env: Obj, inst_opts: Obj, inst_log: Obj, inst_ctx: Obj, bind: Obj, get_env: Obj) -> Closure = "l_Lean_resolveGlobalName___redArg___lam__6___boxed" / 13;
    }

    /// `resolveGlobalName._closed_0`: `fun p => isPrivateName p.1`.
    static IS_PRIVATE_FST: LeanLazy<Obj> = LeanLazy::new(|| rgn_lam_0_pap().into_obj());
    /// `checkPrivateInPublic._lam_0._closed_1/_3`.
    static MSG_PRE: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "Private declaration `",
        ))
    });
    static MSG_POST: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning.",
        ))
    });

    fn bind(bind: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(bind).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
    fn pure(pure: &Obj, x: Obj) -> Obj {
        Closure::cast_ref(pure).apply2(Obj::boxed(0), x)
    }
    fn is_exporting(env: &LeanEnvironment) -> bool {
        use lean_types::lean::environment::LeanEnvironmentApi;
        env.is_exporting()
    }

    /// `checkPrivateInPublic id`: warns about a private declaration accessed publicly.
    #[lean_obj::lean_export("Lean.checkPrivateInPublic", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
    pub fn check_private_in_public(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: lean_types::lean::log::MonadLog<Obj>,
        inst_ctx: lean_types::lean::message::AddMessageContext<Obj>,
        id: Name,
    ) -> Obj {
        let (inst_log, inst_ctx) = (inst_log.into_obj(), inst_ctx.into_obj());
        let b = inst_monad.to_bind().bind().clone();
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let k = check_lam_1_pap(
            p,
            id.into_obj(),
            inst_monad.into_obj(),
            inst_log,
            inst_ctx,
            inst_opts.into_obj(),
            INST_VALUE_BOOL.get().clone(),
            b.clone(),
        );
        bind(&b, inst_env.get_env().clone(), k)
    }

    /// `resolveGlobalName id enableLog`: `ResolveName.resolveGlobalName` at the current
    /// environment, options, namespace and open declarations, warning about a private result
    /// while exporting.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.resolveGlobalName", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8), red_arg_boxed)]
    pub fn resolve_global_name_m(
        inst_monad: Monad<Obj>,
        inst_res: lean_types::lean::resolve_name::MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: lean_types::lean::log::MonadLog<Obj>,
        inst_ctx: lean_types::lean::message::AddMessageContext<Obj>,
        id: Name,
        enable_log: bool,
    ) -> Obj {
        let (inst_res, inst_log, inst_ctx) = (
            inst_res.into_obj(),
            inst_log.into_obj(),
            inst_ctx.into_obj(),
        );
        let b = inst_monad.to_bind().bind().clone();
        let get_env = inst_env.get_env().clone();
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let k = rgn_lam_6_pap(
            inst_res,
            id.into_obj(),
            p,
            Obj::boxed(enable_log as usize),
            IS_PRIVATE_FST.get().clone(),
            inst_monad.into_obj(),
            inst_env.into_obj(),
            inst_opts.into_obj(),
            inst_log,
            inst_ctx,
            b.clone(),
            get_env.clone(),
        );
        bind(&b, get_env, k)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;
        use lean_types::lean::resolve_name::{MonadResolveName, MonadResolveNameApi};

        /// `checkPrivateInPublic`'s test and warning.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.checkPrivateInPublic._redArg._lam_0", boxed)]
        pub fn check_lam_0(
            env: &Obj,
            p: Obj,
            id: Obj,
            inst_monad: Obj,
            inst_log: Obj,
            inst_ctx: Obj,
            inst_opts: Obj,
            warn: u8,
        ) -> Obj {
            let env = LeanEnvironment::cast_ref(env);
            let id = Name::from_obj(id);
            if is_exporting(env) && crate::core::private_name::is_private_name(&id) && warn != 0 {
                let m = MessageData::compose(
                    MSG_PRE.get().clone(),
                    crate::data::vocab::message_format::of_const_name_port(id, false),
                );
                let m = MessageData::compose(m, MSG_POST.get().clone());
                return crate::env::log::log_warning(
                    Monad::from_obj(inst_monad),
                    lean_types::lean::log::MonadLog::from_obj(inst_log),
                    lean_types::lean::message::AddMessageContext::from_obj(inst_ctx),
                    MonadOptions::from_obj(inst_opts),
                    m,
                );
            }
            pure(&p, Obj::boxed(0))
        }
        /// `checkPrivateInPublic`: `backward.privateInPublic.warn.getM >>= …`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.checkPrivateInPublic._redArg._lam_1")]
        pub fn check_lam_1(
            p: Obj,
            id: Obj,
            inst_monad: Obj,
            inst_log: Obj,
            inst_ctx: Obj,
            inst_opts: Obj,
            inst_val: Obj,
            b: Obj,
            env: Obj,
        ) -> Obj {
            let k = check_lam_0_pap(
                env,
                p,
                id,
                inst_monad.clone(),
                inst_log,
                inst_ctx,
                inst_opts.clone(),
            );
            let w = option_get_m(
                inst_monad,
                inst_opts,
                inst_val,
                PRIVATE_IN_PUBLIC_WARN.get().clone(),
            );
            bind(&b, w, k)
        }
        /// `fun p => isPrivateName p.1`.
        #[lean_obj::lean_export("Lean.resolveGlobalName._redArg._lam_0", boxed)]
        pub fn rgn_lam_0(p: &Obj) -> u8 {
            let p = Prod::<Name, Obj>::cast_ref(p);
            crate::core::private_name::is_private_name(p.fst()) as u8
        }
        /// `fun _ => pure res`.
        #[lean_obj::lean_export("Lean.resolveGlobalName._redArg._lam_1")]
        pub fn rgn_lam_1(p: Obj, res: Obj, _unit: Obj) -> Obj {
            pure(&p, res)
        }
        /// `resolveGlobalName`'s check of a private result while exporting.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveGlobalName._redArg._lam_2", boxed)]
        pub fn rgn_lam_2(
            enable_log: u8,
            p: Obj,
            res: Obj,
            pred: Obj,
            inst_monad: Obj,
            inst_env: Obj,
            inst_opts: Obj,
            inst_log: Obj,
            inst_ctx: Obj,
            b: Obj,
            k: Obj,
            env: &Obj,
        ) -> Obj {
            if enable_log == 0 || !is_exporting(LeanEnvironment::cast_ref(env)) {
                return pure(&p, res);
            }
            let pred = Closure::cast_ref(&pred);
            let found = List::<Prod<Name, Obj>>::cast_ref(&res)
                .iter()
                .find(|x| pred.apply1((*x).clone().into_obj()).unbox().unwrap_or(0) != 0)
                .map(|x| x.fst().clone());
            match found {
                Some(prv) => {
                    let c = check_private_in_public(
                        Value::from_obj(inst_monad),
                        Value::from_obj(inst_env),
                        Value::from_obj(inst_opts),
                        Value::from_obj(inst_log),
                        Value::from_obj(inst_ctx),
                        prv,
                    );
                    Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), c, k)
                }
                None => pure(&p, res),
            }
        }
        /// `resolveGlobalName`: the pure resolution, then `getEnv >>= …`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveGlobalName._redArg._lam_3", boxed)]
        pub fn rgn_lam_3(
            env: Obj,
            opts: &Obj,
            ns: Obj,
            id: Obj,
            p: Obj,
            enable_log: u8,
            pred: Obj,
            inst_monad: Obj,
            inst_env: Obj,
            inst_opts: Obj,
            inst_log: Obj,
            inst_ctx: Obj,
            b: Obj,
            get_env: Obj,
            open_decls: Obj,
        ) -> Obj {
            let res = super::super::resolve_global_name(
                LeanEnvironment::from_obj(env),
                Options::cast_ref(opts),
                Name::from_obj(ns),
                List::from_obj(open_decls),
                Name::from_obj(id),
            )
            .into_obj();
            let k1 = rgn_lam_1_pap(p.clone(), res.clone());
            let k = rgn_lam_2_pap(
                Obj::boxed(enable_log as usize),
                p,
                res,
                pred,
                inst_monad,
                inst_env,
                inst_opts,
                inst_log,
                inst_ctx,
                b.clone(),
                k1.into_obj(),
            );
            bind(&b, get_env, k)
        }
        /// `resolveGlobalName`: `getOpenDecls >>= …`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveGlobalName._redArg._lam_4", boxed)]
        pub fn rgn_lam_4(
            env: Obj,
            opts: Obj,
            id: Obj,
            p: Obj,
            enable_log: u8,
            pred: Obj,
            inst_monad: Obj,
            inst_env: Obj,
            inst_opts: Obj,
            inst_log: Obj,
            inst_ctx: Obj,
            b: Obj,
            get_env: Obj,
            get_open_decls: Obj,
            ns: Obj,
        ) -> Obj {
            let k = rgn_lam_3_pap(
                env,
                opts,
                ns,
                id,
                p,
                Obj::boxed(enable_log as usize),
                pred,
                inst_monad,
                inst_env,
                inst_opts,
                inst_log,
                inst_ctx,
                b.clone(),
                get_env,
            );
            bind(&b, get_open_decls, k)
        }
        /// `resolveGlobalName`: `getCurrNamespace >>= …`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveGlobalName._redArg._lam_5", boxed)]
        pub fn rgn_lam_5(
            inst_res: Obj,
            env: Obj,
            id: Obj,
            p: Obj,
            enable_log: u8,
            pred: Obj,
            inst_monad: Obj,
            inst_env: Obj,
            inst_opts: Obj,
            inst_log: Obj,
            inst_ctx: Obj,
            b: Obj,
            get_env: Obj,
            opts: Obj,
        ) -> Obj {
            let inst_res = MonadResolveName::<Obj>::from_obj(inst_res);
            let k = rgn_lam_4_pap(
                env,
                opts,
                id,
                p,
                Obj::boxed(enable_log as usize),
                pred,
                inst_monad,
                inst_env,
                inst_opts,
                inst_log,
                inst_ctx,
                b.clone(),
                get_env,
                inst_res.get_open_decls().clone(),
            );
            bind(&b, inst_res.get_curr_namespace().clone(), k)
        }
        /// `resolveGlobalName`: `getOptions >>= …`.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.resolveGlobalName._redArg._lam_6", boxed)]
        pub fn rgn_lam_6(
            inst_res: Obj,
            id: Obj,
            p: Obj,
            enable_log: u8,
            pred: Obj,
            inst_monad: Obj,
            inst_env: Obj,
            inst_opts: Obj,
            inst_log: Obj,
            inst_ctx: Obj,
            b: Obj,
            get_env: Obj,
            env: Obj,
        ) -> Obj {
            use lean_types::lean::data::options::MonadOptionsApi;
            let get_options = MonadOptions::<Obj>::cast_ref(&inst_opts)
                .get_options()
                .clone();
            let k = rgn_lam_5_pap(
                inst_res,
                env,
                id,
                p,
                Obj::boxed(enable_log as usize),
                pred,
                inst_monad,
                inst_env,
                inst_opts,
                inst_log,
                inst_ctx,
                b.clone(),
                get_env,
            );
            bind(&b, get_options, k)
        }
    }
}

/// `filterFieldList`, `ensureNoOverload`, `ensureNonAmbiguous`, `resolveGlobalConstCore` and
/// `resolveGlobalConstNoOverloadCore` (Lean/ResolveName.lean, over the caller's dictionaries),
/// as the compiled code builds them.
pub mod consts {
    use super::*;
    use lean_types::init::prelude::{
        ApplicativeApi, BindApi, Monad, MonadApi, MonadRefApi, PureApi, Syntax,
    };
    use lean_types::lean::environment::MonadEnv;
    use lean_types::lean::exception::{MonadError, MonadErrorApi};
    use lean_types::lean::message::MessageData;

    lean_obj::import! {

        pap fn ffl_lam_1_pap() -> Closure = "l_Lean_filterFieldList___redArg___lam__1___boxed" / 1;
        pap fn ffl_lam_2_pap(fst: Obj, cs: Obj, pure: Obj) -> Closure = "l_Lean_filterFieldList___redArg___lam__2" / 4;
        pap fn ffl_lam_3_pap(k: Obj) -> Closure = "l_Lean_filterFieldList___redArg___lam__3" / 2;
        pap fn ffl_lam_4_pap(inst_monad: Obj, inst_env: Obj, inst_error: Obj, n: Obj, bind: Obj, k: Obj) -> Closure = "l_Lean_filterFieldList___redArg___lam__4" / 7;
        pap fn core_lam_0_pap(inst_monad: Obj, inst_env: Obj, inst_error: Obj, n: Obj) -> Closure = "l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0" / 5;
        pap fn no_overload_lam_0_pap(inst_monad: Obj, inst_error: Obj, n: Obj) -> Closure = "l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0" / 4;
    }

    /// `filterFieldList._closed_1`: `(·.1)` (the filter `_closed_0` runs as Rust).
    static FST: LeanLazy<Obj> = LeanLazy::new(|| ffl_lam_1_pap().into_obj());
    /// `ensureNoOverload._closed_2/_4`.
    static AMBIGUOUS_PRE: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "Ambiguous identifier `",
        ))
    });
    static AMBIGUOUS_POST: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "`; possible interpretations: ",
        ))
    });

    fn bind(bind: &Obj, x: Obj, k: Closure) -> Obj {
        Closure::cast_ref(bind).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }
    fn pure(pure: &Obj, x: Obj) -> Obj {
        Closure::cast_ref(pure).apply2(Obj::boxed(0), x)
    }
    fn mk_const0(n: &Name) -> lean_types::lean::expr::Expr {
        crate::data::vocab::expr::mk_const(n.clone(), List::nil())
    }

    /// `filterFieldList n cs`: the candidates without fields, else "unknown constant".
    #[lean_obj::lean_export("Lean.filterFieldList", erased = [0], red_arg(x1, x2, x3, x4, x5))]
    pub fn filter_field_list(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        n: Name,
        cs: List<Prod<Name, List<LString>>>,
    ) -> Obj {
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let b = inst_monad.to_bind().bind().clone();
        let kept: Vec<Prod<Name, List<LString>>> = cs
            .iter()
            .filter(|c| c.snd().iter().next().is_none())
            .cloned()
            .collect();
        let empty = kept.is_empty();
        let kept = List::from_vec(kept);
        let k2 = ffl_lam_2_pap(FST.get().clone(), kept.into_obj(), p);
        if !empty {
            return k2.apply1(Obj::boxed(0));
        }
        let mref = inst_error.to_monad_ref().clone();
        let k3 = ffl_lam_3_pap(k2.into_obj());
        let k4 = ffl_lam_4_pap(
            inst_monad.into_obj(),
            inst_env.into_obj(),
            inst_error.into_obj(),
            n.into_obj(),
            b.clone(),
            k3.into_obj(),
        );
        bind(&b, mref.get_ref().clone(), k4)
    }

    /// `ensureNoOverload n cs`: the one candidate, else "Ambiguous identifier".
    #[lean_obj::lean_export("Lean.ensureNoOverload", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn ensure_no_overload(
        inst_monad: Monad<Obj>,
        inst_error: MonadError<Obj>,
        n: Name,
        cs: List<Name>,
    ) -> Obj {
        if cs.len() == 1 {
            let c = cs.iter().next().expect("one").clone();
            return pure(
                &inst_monad.to_applicative().to_pure().pure().clone(),
                c.into_obj(),
            );
        }
        let m = ambiguous_identifier_msg(n, &cs);
        crate::env::exception::throw_error(inst_monad, inst_error, m)
    }

    /// `ensureNoOverload`'s message: "Ambiguous identifier `n`; possible interpretations: [cs]".
    pub fn ambiguous_identifier_msg(n: Name, cs: &List<Name>) -> MessageData {
        let m = MessageData::compose(
            AMBIGUOUS_PRE.get().clone(),
            crate::data::vocab::message::message_of_name(n),
        );
        let m = MessageData::compose(m, AMBIGUOUS_POST.get().clone());
        let items: Vec<MessageData> = cs
            .iter()
            .map(|c| crate::data::vocab::message_format::of_expr_port(mk_const0(c)))
            .collect();
        MessageData::compose(
            m,
            crate::data::vocab::message::message_of_list(List::from_vec(items)),
        )
    }

    /// `ensureNonAmbiguous id cs`: the one candidate, else "ambiguous identifier" at `id`.
    #[lean_obj::lean_export("Lean.ensureNonAmbiguous", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn ensure_non_ambiguous(
        inst_monad: Monad<Obj>,
        inst_error: MonadError<Obj>,
        id: Syntax,
        cs: List<Name>,
    ) -> Obj {
        let mut it = cs.iter();
        match (it.next(), it.next()) {
            // `unreachable!` (Lean/ResolveName.lean:429): its panic, returning `default`
            // (`instInhabitedOfMonad`: `pure default`, the anonymous name).
            (None, _) => crate::data::panic::panic_with_pos(
                pure(
                    &inst_monad.to_applicative().to_pure().pure().clone(),
                    Name::anonymous().into_obj(),
                ),
                "Lean.ResolveName",
                "Lean.ensureNonAmbiguous",
                429,
                11,
                "unreachable code has been reached",
            ),
            (Some(c), None) => pure(
                &inst_monad.to_applicative().to_pure().pure().clone(),
                c.clone().into_obj(),
            ),
            _ => {
                let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    id.clone(),
                    LOption::none(),
                    false,
                );
                let s = slean_init::core_data::init::data::format::basic::pretty(
                    f,
                    &slean_init::lean_globals::init::data::format::basic::DEF_WIDTH
                        .get()
                        .clone(),
                    lean_obj::Nat::small(0),
                    lean_obj::Nat::small(0),
                );
                let items: Vec<String> = cs
                    .iter()
                    .map(|c| {
                        slean_leanobj::print::dbg_to_string(&mk_const0(c))
                            .as_str()
                            .to_string()
                    })
                    .collect();
                let text = format!(
                    "ambiguous identifier `{}`, possible interpretations: [{}]",
                    s.as_str(),
                    items.join(", ")
                );
                let msg = crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::text(LString::new(&text)),
                );
                crate::env::exception::throw_error_at(inst_monad, inst_error, id, msg)
            }
        }
    }

    /// `resolveGlobalConstCore n` (private): `resolveGlobalName n >>= filterFieldList n`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.resolveGlobalConstCore", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
    pub fn resolve_global_const_core(
        inst_monad: Monad<Obj>,
        inst_res: lean_types::lean::resolve_name::MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        inst_log: lean_types::lean::log::MonadLog<Obj>,
        inst_ctx: lean_types::lean::message::AddMessageContext<Obj>,
        inst_error: MonadError<Obj>,
        n: Name,
    ) -> Obj {
        let b = inst_monad.to_bind().bind().clone();
        let k = core_lam_0_pap(
            inst_monad.clone().into_obj(),
            inst_env.clone().into_obj(),
            inst_error.into_obj(),
            n.clone().into_obj(),
        );
        let r = super::global::resolve_global_name_m(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx, n, true,
        );
        bind(&b, r, k)
    }

    /// `resolveGlobalConstNoOverloadCore n`: `resolveGlobalConstCore n >>= ensureNoOverload n`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.resolveGlobalConstNoOverloadCore", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
    pub fn resolve_global_const_no_overload_core(
        inst_monad: Monad<Obj>,
        inst_res: lean_types::lean::resolve_name::MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        inst_log: lean_types::lean::log::MonadLog<Obj>,
        inst_ctx: lean_types::lean::message::AddMessageContext<Obj>,
        inst_error: MonadError<Obj>,
        n: Name,
    ) -> Obj {
        let b = inst_monad.to_bind().bind().clone();
        let k = no_overload_lam_0_pap(
            inst_monad.clone().into_obj(),
            inst_error.clone().into_obj(),
            n.clone().into_obj(),
        );
        let r = resolve_global_const_core(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx, inst_error, n,
        );
        bind(&b, r, k)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun (_, fs) => fs.isEmpty`.
        #[lean_obj::lean_export("Lean.filterFieldList._redArg._lam_0", boxed)]
        pub fn ffl_lam_0(p: &Obj) -> u8 {
            Prod::<Name, List<LString>>::cast_ref(p)
                .snd()
                .iter()
                .next()
                .is_none() as u8
        }
        /// `(·.1)`.
        #[lean_obj::lean_export("Lean.filterFieldList._redArg._lam_1", boxed)]
        pub fn ffl_lam_1(p: &Obj) -> Obj {
            Prod::<Name, Obj>::cast_ref(p).fst().clone().into_obj()
        }
        /// `fun _ => pure (cs.map (·.1))`.
        #[lean_obj::lean_export("Lean.filterFieldList._redArg._lam_2")]
        pub fn ffl_lam_2(_fst: Obj, cs: Obj, p: Obj, _unit: Obj) -> Obj {
            let cs = List::<Prod<Name, Obj>>::from_obj(cs);
            let v: Vec<Name> = cs.iter().map(|c| c.fst().clone()).collect();
            pure(&p, List::from_vec(v).into_obj())
        }
        /// `fun x => k x`.
        #[lean_obj::lean_export("Lean.filterFieldList._redArg._lam_3")]
        pub fn ffl_lam_3(k: Obj, x: Obj) -> Obj {
            Closure::cast_ref(&k).apply1(x)
        }
        /// `fun ref => throwUnknownConstantAt ref n >>= k`.
        #[lean_obj::lean_export("Lean.filterFieldList._redArg._lam_4")]
        pub fn ffl_lam_4(
            inst_monad: Obj,
            inst_env: Obj,
            inst_error: Obj,
            n: Obj,
            b: Obj,
            k: Obj,
            ref_: Obj,
        ) -> Obj {
            let t = crate::env::exception::throw_unknown_constant_at(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_env),
                Value::from_obj(inst_error),
                Syntax::from_obj(ref_),
                Name::from_obj(n),
            );
            Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), t, k)
        }
        /// `resolveGlobalConstCore`'s `filterFieldList n`.
        #[lean_obj::lean_export(
            "_private.Lean.ResolveName.0.Lean.resolveGlobalConstCore._redArg._lam_0"
        )]
        pub fn rgcc_lam_0(inst_monad: Obj, inst_env: Obj, inst_error: Obj, n: Obj, cs: Obj) -> Obj {
            filter_field_list(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_env),
                Value::from_obj(inst_error),
                Name::from_obj(n),
                List::from_obj(cs),
            )
        }
        /// `resolveGlobalConstNoOverloadCore`'s `ensureNoOverload n`.
        #[lean_obj::lean_export("Lean.resolveGlobalConstNoOverloadCore._redArg._lam_0")]
        pub fn no_overload_lam_0(inst_monad: Obj, inst_error: Obj, n: Obj, cs: Obj) -> Obj {
            ensure_no_overload(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_error),
                Name::from_obj(n),
                List::from_obj(cs),
            )
        }
    }
}

/// `preprocessSyntaxAndResolve`, `resolveGlobalConst` and `resolveGlobalConstNoOverload`
/// (Lean/ResolveName.lean, over the caller's dictionaries), as the compiled code builds them.
pub mod const_stx {
    use super::*;
    use lean_types::init::prelude::{
        ApplicativeApi, BindApi, Monad, MonadApi, MonadRefApi, PreresolvedView, PureApi, Syntax,
        SyntaxView,
    };
    use lean_types::lean::environment::MonadEnv;
    use lean_types::lean::exception::{MonadError, MonadErrorApi};
    use lean_types::lean::message::MessageData;

    lean_obj::import! {
        pap fn pre_lam_0_pap() -> Closure = "l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed" / 1;
        pap fn pre_lam_1_pap(stx: Obj, with_ref: Obj, r: Obj) -> Closure = "l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed" / 4;
        pap fn core_pap(ty: Obj, m: Obj, r: Obj, e: Obj, o: Obj, l: Obj, c: Obj, err: Obj) -> Closure = "l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore" / 9;
        pap fn no_overload_lam_0_pap(inst_monad: Obj, inst_error: Obj, stx: Obj) -> Closure = "l_Lean_resolveGlobalConstNoOverload___redArg___lam__0" / 4;
    }

    /// `preprocessSyntaxAndResolve._closed_0`: `fun | .decl n [] => some n | _ => none`.
    static DECL_OF: LeanLazy<Obj> = LeanLazy::new(|| pre_lam_0_pap().into_obj());
    /// `resolveNamespace._closed_4`: `m!"expected identifier"`.
    static EXPECTED_IDENT: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(LString::new(
                "expected identifier",
            )),
        )
    });

    /// `preprocessSyntaxAndResolve stx k`: the identifier's preresolved declarations, else `k`
    /// at the identifier.
    #[lean_obj::lean_export("Lean.preprocessSyntaxAndResolve", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn preprocess_syntax_and_resolve(
        inst_monad: Monad<Obj>,
        inst_error: MonadError<Obj>,
        stx: Syntax,
        k: Obj,
    ) -> Obj {
        let SyntaxView::Ident {
            val, preresolved, ..
        } = stx.view()
        else {
            return crate::env::exception::throw_error_at(
                inst_monad,
                inst_error,
                stx,
                EXPECTED_IDENT.get().clone(),
            );
        };
        let f = Closure::cast_ref(DECL_OF.get());
        let decls: Vec<Name> = preresolved
            .iter()
            .filter_map(|p| {
                LOption::<Name>::from_obj(f.apply1(p.clone().into_obj()))
                    .get()
                    .cloned()
            })
            .collect();
        if !decls.is_empty() {
            let p = inst_monad.to_applicative().to_pure().pure().clone();
            return Closure::cast_ref(&p).apply2(Obj::boxed(0), List::from_vec(decls).into_obj());
        }
        let r = Closure::cast_ref(&k).apply1(val.clone().into_obj());
        let mref = inst_error.to_monad_ref().clone();
        let kk = pre_lam_1_pap(stx.clone().into_obj(), mref.with_ref().clone(), r);
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            mref.get_ref().clone(),
            kk.into_obj(),
        )
    }

    /// `resolveGlobalConst stx`: `preprocessSyntaxAndResolve stx resolveGlobalConstCore`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.resolveGlobalConst", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
    pub fn resolve_global_const(
        inst_monad: Monad<Obj>,
        inst_res: lean_types::lean::resolve_name::MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        inst_log: lean_types::lean::log::MonadLog<Obj>,
        inst_ctx: lean_types::lean::message::AddMessageContext<Obj>,
        inst_error: MonadError<Obj>,
        stx: Syntax,
    ) -> Obj {
        let k = core_pap(
            Obj::boxed(0),
            inst_monad.clone().into_obj(),
            inst_res.into_obj(),
            inst_env.into_obj(),
            inst_opts.into_obj(),
            inst_log.into_obj(),
            inst_ctx.into_obj(),
            inst_error.clone().into_obj(),
        );
        preprocess_syntax_and_resolve(inst_monad, inst_error, stx, k.into_obj())
    }

    /// `resolveGlobalConstNoOverload stx`: `resolveGlobalConst stx >>= ensureNonAmbiguous stx`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.resolveGlobalConstNoOverload", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
    pub fn resolve_global_const_no_overload(
        inst_monad: Monad<Obj>,
        inst_res: lean_types::lean::resolve_name::MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        inst_log: lean_types::lean::log::MonadLog<Obj>,
        inst_ctx: lean_types::lean::message::AddMessageContext<Obj>,
        inst_error: MonadError<Obj>,
        stx: Syntax,
    ) -> Obj {
        let b = inst_monad.to_bind().bind().clone();
        let k = no_overload_lam_0_pap(
            inst_monad.clone().into_obj(),
            inst_error.clone().into_obj(),
            stx.clone().into_obj(),
        );
        let r = resolve_global_const(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx, inst_error, stx,
        );
        Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), r, k.into_obj())
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun | .decl n [] => some n | _ => none`.
        #[lean_obj::lean_export("Lean.preprocessSyntaxAndResolve._redArg._lam_0", boxed)]
        pub fn pre_lam_0(p: &Obj) -> Obj {
            use lean_types::init::prelude::Preresolved;
            match Preresolved::cast_ref(p).view() {
                PreresolvedView::Decl { n, fields } if fields.iter().next().is_none() => {
                    LOption::some(n.clone()).into_obj()
                }
                _ => LOption::<Name>::none().into_obj(),
            }
        }
        /// `withRef (replaceRef stx ref) r`.
        #[lean_obj::lean_export("Lean.preprocessSyntaxAndResolve._redArg._lam_1", boxed)]
        pub fn pre_lam_1(stx: &Obj, with_ref: Obj, r: Obj, ref_: &Obj) -> Obj {
            let r2 = slean_init::core_data::init::prelude::replace_ref(
                Syntax::cast_ref(stx),
                Syntax::cast_ref(ref_),
            );
            Closure::cast_ref(&with_ref).apply3(Obj::boxed(0), r2.into_obj(), r)
        }
        /// `resolveGlobalConstNoOverload`'s `ensureNonAmbiguous stx`.
        #[lean_obj::lean_export("Lean.resolveGlobalConstNoOverload._redArg._lam_0")]
        pub fn rgcno_lam_0(inst_monad: Obj, inst_error: Obj, stx: Obj, cs: Obj) -> Obj {
            super::super::consts::ensure_non_ambiguous(
                Value::from_obj(inst_monad),
                Value::from_obj(inst_error),
                Syntax::from_obj(stx),
                List::from_obj(cs),
            )
        }
    }
}

/// `isInaccessiblePrivateName n` (over the caller's dictionaries) and
/// `instMonadResolveNameOfMonadLift`, as the compiled code builds them.
pub mod inaccessible {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, MonadLift, PureApi};
    use lean_types::lean::data::options::MonadOptions;
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::log::MonadLog;
    use lean_types::lean::message::AddMessageContext;
    use lean_types::lean::resolve_name::MonadResolveName;

    lean_obj::import! {
        pap fn lam_0_pap(env: Obj, n: Obj, pure: Obj, f: Obj, t: Obj) -> Closure = "l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed" / 6;
        pap fn lam_1_pap(env: Obj, n: Obj, pure: Obj, t: Obj, monad: Obj, menv: Obj, mopts: Obj, mlog: Obj, amc: Obj, bind: Obj, f: Obj) -> Closure = "l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed" / 12;
    }

    #[allow(clippy::too_many_arguments)]
    fn lam_2_pap(
        n: Obj,
        pure: Obj,
        t: Obj,
        monad: Obj,
        menv: Obj,
        mopts: Obj,
        mlog: Obj,
        amc: Obj,
        bind: Obj,
        f: Obj,
        inst_bool: Obj,
    ) -> Closure {
        Closure::from_fn_with(
            vec![
                n, pure, t, monad, menv, mopts, mlog, amc, bind, f, inst_bool,
            ],
            1,
            |c, a| {
                lambdas::iipn_lam_2(
                    c[0].clone(),
                    c[1].clone(),
                    c[2].unbox().unwrap_or(0) as u8,
                    c[3].clone(),
                    c[4].clone(),
                    c[5].clone(),
                    c[6].clone(),
                    c[7].clone(),
                    c[8].clone(),
                    c[9].unbox().unwrap_or(0) as u8,
                    c[10].clone(),
                    a[0].clone(),
                )
            },
        )
    }

    fn pure_bool(pure: &Obj, b: bool) -> Obj {
        Closure::cast_ref(pure).apply2(Obj::boxed(0), Obj::boxed(b as usize))
    }

    /// `isInaccessiblePrivateName n`: `false` for a public name; else, under the environment,
    /// `ResolveName.backward.privateInPublic` and `checkPrivateInPublic`.
    #[lean_obj::lean_export("Lean.isInaccessiblePrivateName", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
    pub fn is_inaccessible_private_name(
        inst_log: MonadLog<Obj>,
        inst_amc: AddMessageContext<Obj>,
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        n: Name,
    ) -> Obj {
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        if !crate::core::private_name::is_private_name(&n) {
            return pure_bool(&pure, false);
        }
        let bind = inst_monad.to_bind().bind().clone();
        let get_env = inst_env.get_env().clone();
        let k = lam_2_pap(
            n.into_obj(),
            pure,
            Obj::boxed(1),
            inst_monad.into_obj(),
            inst_env.into_obj(),
            inst_opts.into_obj(),
            inst_log.into_obj(),
            inst_amc.into_obj(),
            bind.clone(),
            Obj::boxed(0),
            global::INST_VALUE_BOOL.get().clone(),
        );
        Closure::cast_ref(&bind).apply4(Obj::boxed(0), Obj::boxed(0), get_env, k.into_obj())
    }

    /// `instMonadResolveNameOfMonadLift`: both fields lifted (the instance object updated in
    /// place when unshared).
    #[lean_obj::lean_export("Lean.instMonadResolveNameOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
    pub fn inst_monad_resolve_name_of_monad_lift(
        lift: MonadLift<Obj>,
        inst: MonadResolveName<Obj>,
    ) -> MonadResolveName<Obj> {
        let lift = lift.into_obj();
        let mut o = inst.into_obj();
        {
            let mut c = o.make_mut().expect("MonadResolveName");
            let ns = c.take(0);
            let ds = c.take(1);
            let l = Closure::cast_ref(&lift);
            c.set(0, l.apply2(Obj::boxed(0), ns));
            c.set(1, l.apply2(Obj::boxed(0), ds));
        }
        MonadResolveName::from_obj(o)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// The module check: `!isModule || !modules[modIdx]?.any (·.importAll)`, or `false` for a
        /// declaration of this module.
        #[lean_obj::lean_export("Lean.isInaccessiblePrivateName._redArg._lam_0", boxed)]
        pub fn iipn_lam_0(env: &Obj, n: &Obj, pure: Obj, f: u8, t: u8, _u: Obj) -> Obj {
            let env = LeanEnvironment::cast_ref(env);
            match crate::env::environment::get_module_idx_for_q(env, Name::cast_ref(n)).get() {
                None => pure_bool(&pure, f != 0),
                Some(idx) => {
                    let header = crate::env::environment::header(env);
                    let is_module = header.is_module();
                    if !is_module {
                        return pure_bool(&pure, t != 0);
                    }
                    let mods = header.modules();
                    let i = idx.to_u64().map_or(usize::MAX, |i| i as usize);
                    match mods.get(i) {
                        Some(m) if m.to_import().import_all() => pure_bool(&pure, f != 0),
                        _ => pure_bool(&pure, is_module),
                    }
                }
            }
        }
        /// After `privateInPublic.getM`: `true` when exporting without it, else
        /// `checkPrivateInPublic n` then the module check.
        #[allow(clippy::too_many_arguments)]
        #[lean_obj::lean_export("Lean.isInaccessiblePrivateName._redArg._lam_1", boxed)]
        pub fn iipn_lam_1(
            env: Obj,
            n: Obj,
            pure: Obj,
            t: u8,
            monad: Obj,
            menv: Obj,
            mopts: Obj,
            mlog: Obj,
            amc: Obj,
            bind: Obj,
            f: u8,
            private_in_public: u8,
        ) -> Obj {
            if LeanEnvironment::cast_ref(&env).is_exporting() && private_in_public == 0 {
                return pure_bool(&pure, t != 0);
            }
            let k = lam_0_pap(
                env,
                n.clone(),
                pure,
                Obj::boxed(f as usize),
                Obj::boxed(t as usize),
            );
            let x = global::check_private_in_public(
                Monad::from_obj(monad),
                MonadEnv::from_obj(menv),
                MonadOptions::from_obj(mopts),
                MonadLog::from_obj(mlog),
                AddMessageContext::from_obj(amc),
                Name::from_obj(n),
            );
            Closure::cast_ref(&bind).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
        }
        /// After `getEnv`: `ResolveName.backward.privateInPublic.getM`.
        #[allow(clippy::too_many_arguments)]
        pub fn iipn_lam_2(
            n: Obj,
            pure: Obj,
            t: u8,
            monad: Obj,
            menv: Obj,
            mopts: Obj,
            mlog: Obj,
            amc: Obj,
            bind: Obj,
            f: u8,
            inst_bool: Obj,
            env: Obj,
        ) -> Obj {
            let k = lam_1_pap(
                env,
                n,
                pure,
                Obj::boxed(t as usize),
                monad.clone(),
                menv,
                mopts.clone(),
                mlog,
                amc,
                bind.clone(),
                Obj::boxed(f as usize),
            );
            let x = crate::data::data::options::generic::option_get_m(
                Monad::from_obj(monad),
                MonadOptions::from_obj(mopts),
                Value::from_obj(inst_bool),
                Value::from_obj(
                    crate::lean_globals::lean::resolve_name::PRIVATE_IN_PUBLIC
                        .get()
                        .clone()
                        .into_obj(),
                ),
            );
            Closure::cast_ref(&bind).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
        }
    }
}

/// `resolveLocalName n` (over the caller's dictionaries), as the compiled code builds it: its
/// `do` steps closures of its lambdas (exported from here), the local-declaration search through
/// `PersistentArray.findSomeRevM?` at `Id`, and `loop` over the name's components.
pub mod local_name {
    // v4.36's algorithm, over v4.36's compiled lambdas; v4.37 rewrote both (auxiliary declarations
    // compete with globals by longest prefix), so it runs Lean's own function (held there).

    use super::*;
    use crate::data::vocab::local_context as ld;
    use lean_types::init::prelude::{
        ApplicativeApi, BindApi, MacroScopesView, MacroScopesViewApi, Monad, MonadApi, PureApi,
    };
    use lean_types::lean::data::options::MonadOptions;
    use lean_types::lean::environment::MonadEnv;
    use lean_types::lean::local_context::{LocalContext, LocalDecl};
    use lean_types::lean::log::MonadLog;
    use lean_types::lean::message::AddMessageContext;
    use lean_types::lean::resolve_name::MonadResolveName;

    lean_obj::import! {
        pap fn quick_cmp_pap() -> Closure = "l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed" / 2;
        pap fn ffl_filter_pap() -> Closure = "l_Lean_filterFieldList___redArg___lam__0___boxed" / 1;
        fn list_filter(f: Obj, xs: Obj, acc: Obj) -> Obj = "l_List_filterTR_loop___redArg";
    }

    fn lam_0_pap() -> Closure {
        Closure::from_fn(2, |a| lambdas::rln_lam_0(a[0].clone(), &a[1]))
    }
    #[allow(clippy::too_many_arguments)]
    fn lam_1_pap(
        c1: Obj,
        given_name: Obj,
        skip: Obj,
        cmp: Obj,
        aux: Obj,
        ns: Obj,
        view: Obj,
    ) -> Closure {
        Closure::from_fn_with(vec![c1, given_name, skip, cmp, aux, ns, view], 1, |c, a| {
            lambdas::rln_lam_1(
                c[0].clone(),
                c[1].clone(),
                c[2].unbox().unwrap_or(0) as u8,
                c[3].clone(),
                c[4].clone(),
                c[5].clone(),
                c[6].clone(),
                a[0].clone(),
            )
        })
    }
    fn lam_2_pap(none_: Obj, c1: Obj, given_name: Obj) -> Closure {
        Closure::from_fn_with(vec![none_, c1, given_name], 1, |c, a| {
            lambdas::rln_lam_2(&c[0], c[1].clone(), c[2].clone(), a[0].clone())
        })
    }
    fn lam_3_pap(lctx: Obj, c1: Obj, cmp: Obj, aux: Obj, ns: Obj) -> Closure {
        Closure::from_fn_with(vec![lctx, c1, cmp, aux, ns], 2, |c, a| {
            lambdas::rln_lam_3(
                c[0].clone(),
                c[1].clone(),
                c[2].clone(),
                c[3].clone(),
                c[4].clone(),
                a[0].clone(),
                a[1].unbox().unwrap_or(0) as u8,
            )
        })
    }
    #[allow(clippy::too_many_arguments)]
    fn lam_4_pap(
        n: Obj,
        lctx: Obj,
        c1: Obj,
        cmp: Obj,
        aux: Obj,
        monad: Obj,
        mrn: Obj,
        menv: Obj,
        mopts: Obj,
        mlog: Obj,
        amc: Obj,
    ) -> Closure {
        Closure::from_fn_with(
            vec![n, lctx, c1, cmp, aux, monad, mrn, menv, mopts, mlog, amc],
            1,
            |c, a| {
                lambdas::rln_lam_4(
                    c[0].clone(),
                    c[1].clone(),
                    c[2].clone(),
                    c[3].clone(),
                    c[4].clone(),
                    c[5].clone(),
                    c[6].clone(),
                    c[7].clone(),
                    c[8].clone(),
                    c[9].clone(),
                    c[10].clone(),
                    a[0].clone(),
                )
            },
        )
    }
    #[allow(clippy::too_many_arguments)]
    fn lam_5_pap(
        mrn: Obj,
        n: Obj,
        lctx: Obj,
        c1: Obj,
        cmp: Obj,
        monad: Obj,
        menv: Obj,
        mopts: Obj,
        mlog: Obj,
        amc: Obj,
        bind_: Obj,
    ) -> Closure {
        Closure::from_fn_with(
            vec![mrn, n, lctx, c1, cmp, monad, menv, mopts, mlog, amc, bind_],
            1,
            |c, a| {
                lambdas::rln_lam_5(
                    c[0].clone(),
                    c[1].clone(),
                    c[2].clone(),
                    c[3].clone(),
                    c[4].clone(),
                    c[5].clone(),
                    c[6].clone(),
                    c[7].clone(),
                    c[8].clone(),
                    c[9].clone(),
                    c[10].clone(),
                    a[0].clone(),
                )
            },
        )
    }
    #[allow(clippy::too_many_arguments)]
    fn lam_6_pap(
        mrn: Obj,
        n: Obj,
        c1: Obj,
        cmp: Obj,
        monad: Obj,
        menv: Obj,
        mopts: Obj,
        mlog: Obj,
        amc: Obj,
        bind_: Obj,
        get_lctx: Obj,
    ) -> Closure {
        Closure::from_fn_with(
            vec![
                mrn, n, c1, cmp, monad, menv, mopts, mlog, amc, bind_, get_lctx,
            ],
            1,
            |c, a| {
                lambdas::rln_lam_6(
                    c[0].clone(),
                    c[1].clone(),
                    c[2].clone(),
                    c[3].clone(),
                    c[4].clone(),
                    c[5].clone(),
                    c[6].clone(),
                    c[7].clone(),
                    c[8].clone(),
                    c[9].clone(),
                    c[10].clone(),
                    a[0].clone(),
                )
            },
        )
    }
    fn loop_lam_0_pap(filter: Obj, k: Obj, t: Obj, gdf: Obj) -> Closure {
        Closure::from_fn_with(vec![filter, k, t, gdf], 1, |c, a| {
            lambdas::rln_loop_lam_0(
                c[0].clone(),
                c[1].clone(),
                c[2].unbox().unwrap_or(0) as u8,
                c[3].unbox().unwrap_or(0) as u8,
                a[0].clone(),
            )
        })
    }
    #[allow(clippy::too_many_arguments)]
    fn loop_lam_1_pap(
        s: Obj,
        projs: Obj,
        monad: Obj,
        mrn: Obj,
        menv: Obj,
        mopts: Obj,
        mlog: Obj,
        amc: Obj,
        view: Obj,
        fld: Obj,
        pre: Obj,
    ) -> Closure {
        Closure::from_fn_with(
            vec![s, projs, monad, mrn, menv, mopts, mlog, amc, view, fld, pre],
            2,
            |c, a| {
                lambdas::rln_loop_lam_1(
                    c[0].clone(),
                    c[1].clone(),
                    c[2].clone(),
                    c[3].clone(),
                    c[4].clone(),
                    c[5].clone(),
                    c[6].clone(),
                    c[7].clone(),
                    c[8].clone(),
                    c[9].clone(),
                    c[10].clone(),
                    a[0].clone(),
                    a[1].unbox().unwrap_or(0) as u8,
                )
            },
        )
    }

    /// `_closed_0`/`_closed_1`, `filterFieldList._closed_0`: built once.
    static CMP: LeanLazy<Obj> = LeanLazy::new(|| quick_cmp_pap().into_obj());
    static MATCH_LOCAL_DECL: LeanLazy<Obj> = LeanLazy::new(|| lam_0_pap().into_obj());
    static FIELDLESS: LeanLazy<Obj> = LeanLazy::new(|| ffl_filter_pap().into_obj());

    fn bind_of(m: &Monad<Obj>) -> Obj {
        m.to_bind().bind().clone()
    }
    fn pure_of(m: &Monad<Obj>) -> Obj {
        m.to_applicative().to_pure().pure().clone()
    }
    fn bind(b: &Obj, x: Obj, k: Obj) -> Obj {
        Closure::cast_ref(b).apply4(Obj::boxed(0), Obj::boxed(0), x, k)
    }
    fn none() -> Obj {
        lean_types::Option::<Obj>::from_option(None).into_obj()
    }
    fn view_with_name(view: &MacroScopesView, n: Name) -> MacroScopesView {
        view.clone().with_name(n)
    }

    /// `resolveLocalName n`.
    #[allow(clippy::too_many_arguments)]
    pub fn resolve_local_name(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        inst_lctx: lean_types::lean::local_context::MonadLCtx<Obj>,
        n: Name,
    ) -> Obj {
        let inst_lctx = inst_lctx.into_obj();
        let b = bind_of(&inst_monad);
        let k = lam_6_pap(
            inst_res.into_obj(),
            n.into_obj(),
            MATCH_LOCAL_DECL.get().clone(),
            CMP.get().clone(),
            inst_monad.into_obj(),
            inst_env.into_obj(),
            inst_opts.into_obj(),
            inst_log.into_obj(),
            inst_ctx.into_obj(),
            b.clone(),
            inst_lctx.clone(),
        );
        bind(&b, inst_lctx, k.into_obj())
    }

    /// `resolveLocalName.loop n projs globalDeclFound`.
    #[allow(clippy::too_many_arguments)]
    pub fn resolve_local_name_loop(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        view: MacroScopesView,
        find_local_decl: Obj,
        n: Name,
        projs: List<LString>,
        global_decl_found: bool,
    ) -> Obj {
        let b = bind_of(&inst_monad);
        let p = pure_of(&inst_monad);
        let given = view_with_name(&view, n.clone());
        let skip = global_decl_found && projs.iter().next().is_some();
        let r = Closure::cast_ref(&find_local_decl)
            .apply2(given.clone().into_obj(), Obj::boxed(skip as usize));
        match lean_types::Option::<LocalDecl>::cast_ref(&r).get() {
            Some(d) => {
                let e = ld::to_expr(d.clone());
                let pr = Prod::<Obj, Obj>::new(e.into_obj(), projs.into_obj()).into_obj();
                let some = lean_types::Option::<Obj>::from_option(Some(pr)).into_obj();
                Closure::cast_ref(&p).apply2(Obj::boxed(0), some)
            }
            None => match n.view() {
                NameView::Str { pre, str } => {
                    let k1 = loop_lam_1_pap(
                        str.clone().into_obj(),
                        projs.into_obj(),
                        inst_monad.clone().into_obj(),
                        inst_res.clone().into_obj(),
                        inst_env.clone().into_obj(),
                        inst_opts.clone().into_obj(),
                        inst_log.clone().into_obj(),
                        inst_ctx.clone().into_obj(),
                        view.into_obj(),
                        find_local_decl,
                        pre.clone().into_obj(),
                    );
                    if global_decl_found {
                        Closure::cast_ref(&k1.into_obj()).apply2(Obj::boxed(0), Obj::boxed(1))
                    } else {
                        let k0 = loop_lam_0_pap(
                            FIELDLESS.get().clone(),
                            k1.into_obj(),
                            Obj::boxed(1),
                            Obj::boxed(0),
                        );
                        let x = global::resolve_global_name_m(
                            inst_monad,
                            inst_res,
                            inst_env,
                            inst_opts,
                            inst_log,
                            inst_ctx,
                            slean_init::core_data::init::prelude::macro_scopes_view_review(given),
                            false,
                        );
                        bind(&b, x, k0.into_obj())
                    }
                }
                _ => Closure::cast_ref(&p).apply2(Obj::boxed(0), none()),
            },
        }
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `matchLocalDecl?`: the declaration when its user name is the given one.
        pub fn rln_lam_0(d: Obj, given: &Obj) -> Obj {
            let decl = LocalDecl::from_obj(d);
            if ld::user_name(&decl) == *Name::cast_ref(given) {
                lean_types::Option::<Obj>::from_option(Some(decl.into_obj())).into_obj()
            } else {
                none()
            }
        }
        /// `findLocalDecl?`'s first-pass match (`matchAuxRecDecl?` for auxiliary declarations with
        /// a full name).
        #[allow(clippy::too_many_arguments)]
        pub fn rln_lam_1(
            c1: Obj,
            given_name: Obj,
            skip: u8,
            _cmp: Obj,
            aux: Obj,
            curr_ns: Obj,
            given_view: Obj,
            ld_opt: Obj,
        ) -> Obj {
            use slean_rt::containers::TreeMapExt;
            let Some(d) = lean_types::Option::<LocalDecl>::cast_ref(&ld_opt)
                .get()
                .cloned()
            else {
                return ld_opt;
            };
            if !ld::is_aux_decl(&d) {
                return Closure::cast_ref(&c1).apply2(d.into_obj(), given_name);
            }
            if skip != 0 {
                return none();
            }
            let aux =
                lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::cast_ref(&aux);
            let fvar_name = Name::from_obj(ld::fvar_id(&d).into_obj());
            let Some(full) = aux
                .get(slean_rt::containers::name::quick_cmp, &fvar_name)
                .cloned()
            else {
                return Closure::cast_ref(&c1).apply2(d.into_obj(), given_name);
            };
            let given_view = MacroScopesView::from_obj(given_view);
            let curr_ns = Name::from_obj(curr_ns);
            let full_view = slean_init::core_data::init::prelude::extract_macro_scopes(full);
            let user = crate::core::private_name::private_to_user_name_q(full_view.name().clone())
                .get()
                .cloned()
                .unwrap_or_else(|| full_view.name().clone());
            let full_view = full_view.with_name(user);
            let full_name =
                slean_init::core_data::init::prelude::macro_scopes_view_review(full_view.clone());
            if is_prefix_of(&curr_ns, &full_name) {
                let local_view =
                    slean_init::core_data::init::prelude::extract_macro_scopes(ld::user_name(&d));
                if crate::data::data::name_map::basic::macro_scopes_view_is_suffix_of(
                    &local_view,
                    &given_view,
                ) && crate::data::data::name_map::basic::macro_scopes_view_is_suffix_of(
                    &given_view,
                    &full_view,
                ) {
                    ld_opt
                } else {
                    none()
                }
            } else {
                super::super::exports::resolve_local_name_go(d, given_view, &full_name, curr_ns)
                    .into_obj()
            }
        }
        /// `findLocalDecl?`'s second pass: auxiliary declarations matched exactly.
        pub fn rln_lam_2(none_: &Obj, c1: Obj, given_name: Obj, ld_opt: Obj) -> Obj {
            let Some(d) = lean_types::Option::<LocalDecl>::cast_ref(&ld_opt)
                .get()
                .cloned()
            else {
                return ld_opt;
            };
            if ld::is_aux_decl(&d) {
                Closure::cast_ref(&c1).apply2(d.into_obj(), given_name)
            } else {
                none_.clone()
            }
        }
        /// `findLocalDecl? givenNameView skipAuxDecl`.
        pub fn rln_lam_3(
            lctx: Obj,
            c1: Obj,
            cmp: Obj,
            aux: Obj,
            curr_ns: Obj,
            given_view: Obj,
            skip: u8,
        ) -> Obj {
            let decls = LocalContext::cast_ref(&lctx).decls().clone();
            let given_name = slean_init::core_data::init::prelude::macro_scopes_view_review(
                MacroScopesView::from_obj(given_view.clone()),
            );
            let id = crate::data::vocab::metavar_context::state_insts::ID_MONAD
                .get()
                .clone();
            let f = lam_1_pap(
                c1.clone(),
                given_name.clone().into_obj(),
                Obj::boxed(skip as usize),
                cmp,
                aux,
                curr_ns,
                given_view,
            );
            let r: Obj = crate::data::data::persistent_array::find_some_rev_m_q(
                id.clone(),
                Value::from_obj(decls.clone().into_obj()),
                f.into_obj(),
            );
            if lean_types::Option::<Obj>::cast_ref(&r).get().is_none() && skip == 0 {
                let f2 = lam_2_pap(r, c1, given_name.into_obj());
                crate::data::data::persistent_array::find_some_rev_m_q(
                    id,
                    Value::from_obj(decls.into_obj()),
                    f2.into_obj(),
                )
            } else {
                r
            }
        }
        /// After `getCurrNamespace`: `loop view.name [] false`.
        #[allow(clippy::too_many_arguments)]
        pub fn rln_lam_4(
            n: Obj,
            lctx: Obj,
            c1: Obj,
            cmp: Obj,
            aux: Obj,
            monad: Obj,
            mrn: Obj,
            menv: Obj,
            mopts: Obj,
            mlog: Obj,
            amc: Obj,
            curr_ns: Obj,
        ) -> Obj {
            let view =
                slean_init::core_data::init::prelude::extract_macro_scopes(Name::from_obj(n));
            let name = view.name().clone();
            let fld = lam_3_pap(lctx, c1, cmp, aux, curr_ns);
            resolve_local_name_loop(
                Value::from_obj(monad),
                Value::from_obj(mrn),
                Value::from_obj(menv),
                Value::from_obj(mopts),
                Value::from_obj(mlog),
                Value::from_obj(amc),
                view,
                fld.into_obj(),
                name,
                List::nil(),
                false,
            )
        }
        /// After the second `getLCtx`: `getCurrNamespace`, with its `auxDeclToFullName`.
        #[allow(clippy::too_many_arguments)]
        pub fn rln_lam_5(
            mrn: Obj,
            n: Obj,
            lctx: Obj,
            c1: Obj,
            cmp: Obj,
            monad: Obj,
            menv: Obj,
            mopts: Obj,
            mlog: Obj,
            amc: Obj,
            bind_: Obj,
            lctx2: Obj,
        ) -> Obj {
            let aux = lctx2.ctor().expect("LocalContext").field(2).clone();
            let get_ns = MonadResolveName::<Obj>::cast_ref(&mrn)
                .get_curr_namespace()
                .clone();
            let k = lam_4_pap(n, lctx, c1, cmp, aux, monad, mrn, menv, mopts, mlog, amc);
            bind(&bind_, get_ns, k.into_obj())
        }
        /// After the first `getLCtx`: the second one.
        #[allow(clippy::too_many_arguments)]
        pub fn rln_lam_6(
            mrn: Obj,
            n: Obj,
            c1: Obj,
            cmp: Obj,
            monad: Obj,
            menv: Obj,
            mopts: Obj,
            mlog: Obj,
            amc: Obj,
            bind_: Obj,
            get_lctx: Obj,
            lctx: Obj,
        ) -> Obj {
            let k = lam_5_pap(
                mrn,
                n,
                lctx,
                c1,
                cmp,
                monad,
                menv,
                mopts,
                mlog,
                amc,
                bind_.clone(),
            );
            bind(&bind_, get_lctx, k.into_obj())
        }
        /// After `resolveGlobalName`: whether it found a field-less global.
        pub fn rln_loop_lam_0(filter: Obj, k: Obj, t: u8, gdf: u8, r: Obj) -> Obj {
            let found = list_filter(filter, r, List::<Obj>::nil().into_obj());
            let found = List::<Obj>::cast_ref(&found).iter().next().is_some();
            let next = if found { t } else { gdf };
            Closure::cast_ref(&k).apply2(Obj::boxed(0), Obj::boxed(next as usize))
        }
        /// `loop pre (s :: projs) globalDeclFoundNext`.
        #[allow(clippy::too_many_arguments)]
        pub fn rln_loop_lam_1(
            s: Obj,
            projs: Obj,
            monad: Obj,
            mrn: Obj,
            menv: Obj,
            mopts: Obj,
            mlog: Obj,
            amc: Obj,
            view: Obj,
            fld: Obj,
            pre: Obj,
            _u: Obj,
            gdf: u8,
        ) -> Obj {
            use lean_types::ListApi;
            let projs = List::<LString>::cons(LString::from_obj(s), List::from_obj(projs));
            resolve_local_name_loop(
                Value::from_obj(monad),
                Value::from_obj(mrn),
                Value::from_obj(menv),
                Value::from_obj(mopts),
                Value::from_obj(mlog),
                Value::from_obj(amc),
                MacroScopesView::from_obj(view),
                fld,
                Name::from_obj(pre),
                projs,
                gdf != 0,
            )
        }
    }
}

/// `unresolveNameGlobal?` with its `where` helpers `tryResolve` and `unresolveNameCore`,
/// `unresolveNameGlobal` and the `AvoidingLocals` variants (over the caller's dictionaries).
/// Lean runs the helpers in `OptionT m`; here they run in `m` over `Option`, each `<|>`, `guard`
/// and `try … catch` a match on the option the step returns: the same actions in the same order,
/// with the same results.
pub mod unresolve {
    use super::*;
    use lean_types::init::prelude::{
        ApplicativeApi, BindApi, FunctorApi, MacroScopesView, MacroScopesViewApi, Monad, MonadApi,
        PureApi,
    };
    use lean_types::lean::data::options::MonadOptions;
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::local_context::MonadLCtx;
    use lean_types::lean::log::MonadLog;
    use lean_types::lean::message::AddMessageContext;
    use lean_types::lean::resolve_name::MonadResolveName;

    lean_obj::import! {
        pap fn option_is_none_pap(a: Obj) -> Closure = "l_Option_isNone___boxed" / 2;
    }
    /// `AvoidingLocals?._lam_0._closed_0`: `Option.isNone`.
    static IS_NONE: LeanLazy<Obj> = LeanLazy::new(|| option_is_none_pap(Obj::boxed(0)).into_obj());

    /// The caller's dictionaries, carried through the closures as their first captures.
    #[derive(Clone)]
    struct D([Obj; 6]);
    const ND: usize = 6;
    impl D {
        fn from_caps(c: &[Obj]) -> D {
            D([
                c[0].clone(),
                c[1].clone(),
                c[2].clone(),
                c[3].clone(),
                c[4].clone(),
                c[5].clone(),
            ])
        }
        fn caps(&self, extra: Vec<Obj>) -> Vec<Obj> {
            let mut v = self.0.to_vec();
            v.extend(extra);
            v
        }
        fn monad(&self) -> &Monad<Obj> {
            Monad::cast_ref(&self.0[0])
        }
        fn pure(&self, v: Obj) -> Obj {
            let p = self.monad().to_applicative().to_pure().pure().clone();
            Closure::cast_ref(&p).apply2(Obj::boxed(0), v)
        }
        fn bind(&self, x: Obj, k: Closure) -> Obj {
            let b = self.monad().to_bind().bind().clone();
            Closure::cast_ref(&b).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
        }
        fn resolve_global_name(&self, n: Name) -> Obj {
            let d = &self.0;
            global::resolve_global_name_m(
                Value::from_obj(d[0].clone()),
                Value::from_obj(d[1].clone()),
                Value::from_obj(d[2].clone()),
                Value::from_obj(d[3].clone()),
                Value::from_obj(d[4].clone()),
                Value::from_obj(d[5].clone()),
                n,
                false,
            )
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn dicts(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
    ) -> D {
        D([
            inst_monad.into_obj(),
            inst_res.into_obj(),
            inst_env.into_obj(),
            inst_opts.into_obj(),
            inst_log.into_obj(),
            inst_ctx.into_obj(),
        ])
    }
    fn none() -> Obj {
        lean_types::Option::<Obj>::from_option(None).into_obj()
    }
    fn some(o: Obj) -> Obj {
        lean_types::Option::<Obj>::from_option(Some(o)).into_obj()
    }
    fn is_some(o: &Obj) -> bool {
        lean_types::Option::<Obj>::cast_ref(o).get().is_some()
    }
    fn root_namespace_append(n: &Name) -> Name {
        slean_init::core_data::init::prelude::name_append(ROOT_NAMESPACE.get().clone(), n.clone())
    }

    /// `tryResolve view? n`: `n` with `view?`'s macro scopes, when it resolves to exactly `n₀`
    /// and passes `filter`.
    fn try_resolve_d(d: &D, n0: &Obj, filter: &Obj, view_q: &Obj, n: Name) -> Obj {
        let n2 = match lean_types::Option::<MacroScopesView>::cast_ref(view_q).get() {
            Some(v) => slean_init::core_data::init::prelude::macro_scopes_view_review(
                v.clone().with_name(n),
            ),
            None => n,
        };
        let x = d.resolve_global_name(n2.clone());
        let k = Closure::from_fn_with(
            d.caps(vec![n0.clone(), filter.clone(), n2.into_obj()]),
            1,
            |c, args| {
                let d = D::from_caps(c);
                let (n0, filter, n2) = (&c[ND], &c[ND + 1], &c[ND + 2]);
                let rs = List::<Prod<Name, List<LString>>>::cast_ref(&args[0]);
                let mut it = rs.iter();
                let (Some(p), None) = (it.next(), it.next()) else {
                    return d.pure(none());
                };
                if p.fst() != Name::cast_ref(n0) {
                    return d.pure(none());
                }
                let fx = Closure::cast_ref(filter).apply1(n2.clone());
                let k = Closure::from_fn_with(d.caps(vec![n2.clone()]), 1, |c, args| {
                    let d = D::from_caps(c);
                    if args[0].unbox() == Some(1) {
                        d.pure(some(c[ND].clone()))
                    } else {
                        d.pure(none())
                    }
                });
                d.bind(fx, k)
            },
        );
        d.bind(x, k)
    }

    /// `unresolveNameCore view? n`: the shortest suffix of `n` (its private prefix dropped) that
    /// `tryResolve` accepts.
    fn unresolve_name_core_d(d: &D, n0: &Obj, filter: &Obj, view_q: &Obj, n: Name) -> Obj {
        if slean_init::core_data::init::prelude::name_has_macro_scopes(&n) {
            return d.pure(none());
        }
        let n = crate::core::private_name::private_to_user_name(n);
        let comps: Vec<Name> = crate::data::data::name::components_rev(n)
            .iter()
            .cloned()
            .collect();
        core_loop(
            d,
            n0,
            filter,
            view_q,
            LArray::from_vec(comps),
            0,
            Name::anonymous(),
        )
    }
    fn core_loop(
        d: &D,
        n0: &Obj,
        filter: &Obj,
        view_q: &Obj,
        comps: LArray<Name>,
        i: usize,
        candidate: Name,
    ) -> Obj {
        let Some(c) = comps.get(i).cloned() else {
            return d.pure(none());
        };
        let candidate = slean_init::core_data::init::prelude::name_append_core(&c, candidate);
        let x = try_resolve_d(d, n0, filter, view_q, candidate.clone());
        let k = Closure::from_fn_with(
            d.caps(vec![
                n0.clone(),
                filter.clone(),
                view_q.clone(),
                comps.into_obj(),
                Obj::boxed(i + 1),
                candidate.into_obj(),
            ]),
            1,
            |c, args| {
                let d = D::from_caps(c);
                if is_some(&args[0]) {
                    return d.pure(args[0].clone());
                }
                let comps = LArray::<Name>::cast_ref(&c[ND + 3]).clone();
                let i = c[ND + 4].unbox().expect("index");
                let candidate = Name::cast_ref(&c[ND + 5]).clone();
                core_loop(&d, &c[ND], &c[ND + 1], &c[ND + 2], comps, i, candidate)
            },
        );
        d.bind(x, k)
    }
    /// `aliases.firstM (unresolveNameCore none) <|> unresolveNameCore view (rootNamespace ++ n₁)`.
    fn aliases_loop(
        d: &D,
        n0: &Obj,
        filter: &Obj,
        view_q: &Obj,
        n1: &Name,
        aliases: LArray<Name>,
        i: usize,
    ) -> Obj {
        let Some(a) = aliases.get(i).cloned() else {
            return unresolve_name_core_d(d, n0, filter, view_q, root_namespace_append(n1));
        };
        let x = unresolve_name_core_d(d, n0, filter, &none(), a);
        let k = Closure::from_fn_with(
            d.caps(vec![
                n0.clone(),
                filter.clone(),
                view_q.clone(),
                n1.clone().into_obj(),
                aliases.into_obj(),
                Obj::boxed(i + 1),
            ]),
            1,
            |c, args| {
                let d = D::from_caps(c);
                if is_some(&args[0]) {
                    return d.pure(args[0].clone());
                }
                let n1 = Name::cast_ref(&c[ND + 3]).clone();
                let aliases = LArray::<Name>::cast_ref(&c[ND + 4]).clone();
                let i = c[ND + 5].unbox().expect("index");
                aliases_loop(&d, &c[ND], &c[ND + 1], &c[ND + 2], &n1, aliases, i)
            },
        );
        d.bind(x, k)
    }

    fn unresolve_name_global_q_d(
        d: &D,
        n0: Name,
        full_names: bool,
        allow_horiz: bool,
        filter: Obj,
    ) -> Obj {
        let view = slean_init::core_data::init::prelude::extract_macro_scopes(n0.clone());
        let n1 = crate::core::private_name::private_to_user_name(view.name().clone());
        let view_q = lean_types::Option::<MacroScopesView>::from_option(Some(view)).into_obj();
        let n0 = n0.into_obj();
        if full_names {
            let x = try_resolve_d(d, &n0, &filter, &view_q, n1.clone());
            let k = Closure::from_fn_with(
                d.caps(vec![n0, filter, view_q, n1.into_obj()]),
                1,
                |c, args| {
                    let d = D::from_caps(c);
                    if is_some(&args[0]) {
                        return d.pure(args[0].clone());
                    }
                    let n1 = Name::cast_ref(&c[ND + 3]);
                    try_resolve_d(
                        &d,
                        &c[ND],
                        &c[ND + 1],
                        &c[ND + 2],
                        root_namespace_append(n1),
                    )
                },
            );
            return d.bind(x, k);
        }
        let get_env = MonadEnv::<Obj>::cast_ref(&d.0[2]).get_env().clone();
        let k = Closure::from_fn_with(
            d.caps(vec![
                n0,
                filter,
                view_q,
                n1.into_obj(),
                Obj::boxed(allow_horiz as usize),
            ]),
            1,
            |c, args| {
                let d = D::from_caps(c);
                let (n0, n1) = (Name::cast_ref(&c[ND]), Name::cast_ref(&c[ND + 3]));
                let env = LeanEnvironment::cast_ref(&args[0]).clone();
                let mut aliases: Vec<Name> =
                    get_rev_aliases(env, n0.clone()).iter().cloned().collect();
                if c[ND + 4].unbox() != Some(1) {
                    let p1 = crate::data::data::name::get_prefix(n1);
                    aliases.retain(|n| is_prefix_of(&crate::data::data::name::get_prefix(n), &p1));
                }
                aliases_loop(
                    &d,
                    &c[ND],
                    &c[ND + 1],
                    &c[ND + 2],
                    n1,
                    LArray::from_vec(aliases),
                    0,
                )
            },
        );
        d.bind(get_env, k)
    }

    /// `unresolveNameGlobal? n₀ fullNames allowHorizAliases filter`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.unresolveNameGlobal?", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10), red_arg_boxed)]
    pub fn unresolve_name_global_q(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        n0: Name,
        full_names: bool,
        allow_horiz_aliases: bool,
        filter: Obj,
    ) -> Obj {
        let d = dicts(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx,
        );
        unresolve_name_global_q_d(&d, n0, full_names, allow_horiz_aliases, filter)
    }
    /// `unresolveNameGlobal?.tryResolve n₀ filter view? n`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.unresolveNameGlobal?.tryResolve", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10))]
    pub fn try_resolve(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        n0: Name,
        filter: Obj,
        view_q: lean_types::Option<MacroScopesView>,
        n: Name,
    ) -> Obj {
        let d = dicts(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx,
        );
        try_resolve_d(&d, &n0.into_obj(), &filter, &view_q.into_obj(), n)
    }
    /// `unresolveNameGlobal?.unresolveNameCore n₀ filter view? n`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.unresolveNameGlobal?.unresolveNameCore", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10))]
    pub fn unresolve_name_core(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        n0: Name,
        filter: Obj,
        view_q: lean_types::Option<MacroScopesView>,
        n: Name,
    ) -> Obj {
        let d = dicts(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx,
        );
        unresolve_name_core_d(&d, &n0.into_obj(), &filter, &view_q.into_obj(), n)
    }
    /// `(← unresolveNameGlobal? n₀ …).getD n₀`.
    fn get_d(d: &D, x: Obj, n0: Name) -> Obj {
        let k = Closure::from_fn_with(d.caps(vec![n0.into_obj()]), 1, |c, args| {
            let d = D::from_caps(c);
            let r = lean_types::Option::<Obj>::cast_ref(&args[0]).get().cloned();
            d.pure(r.unwrap_or_else(|| c[ND].clone()))
        });
        d.bind(x, k)
    }
    /// `unresolveNameGlobal n₀ fullNames allowHorizAliases filter`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.unresolveNameGlobal", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10), red_arg_boxed)]
    pub fn unresolve_name_global(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        n0: Name,
        full_names: bool,
        allow_horiz_aliases: bool,
        filter: Obj,
    ) -> Obj {
        let d = dicts(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx,
        );
        let x = unresolve_name_global_q_d(&d, n0.clone(), full_names, allow_horiz_aliases, filter);
        get_d(&d, x, n0)
    }
    /// `fun n => Option.isNone <$> resolveLocalName n`.
    fn avoiding_locals_filter(d: &D, inst_lctx: MonadLCtx<Obj>) -> Obj {
        Closure::from_fn_with(d.caps(vec![inst_lctx.into_obj()]), 1, |c, args| {
            let d = D::from_caps(c);
            let x = super::local_name::resolve_local_name(
                Value::from_obj(d.0[0].clone()),
                Value::from_obj(d.0[1].clone()),
                Value::from_obj(d.0[2].clone()),
                Value::from_obj(d.0[3].clone()),
                Value::from_obj(d.0[4].clone()),
                Value::from_obj(d.0[5].clone()),
                Value::from_obj(c[ND].clone()),
                Name::from_obj(args[0].clone()),
            );
            let map = d.monad().to_applicative().to_functor().map().clone();
            Closure::cast_ref(&map).apply4(Obj::boxed(0), Obj::boxed(0), IS_NONE.get().clone(), x)
        })
        .into_obj()
    }
    /// `unresolveNameGlobalAvoidingLocals? n₀ fullNames`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.unresolveNameGlobalAvoidingLocals?", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9), red_arg_boxed)]
    pub fn unresolve_name_global_avoiding_locals_q(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        inst_lctx: MonadLCtx<Obj>,
        n0: Name,
        full_names: bool,
    ) -> Obj {
        let d = dicts(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx,
        );
        let filter = avoiding_locals_filter(&d, inst_lctx);
        unresolve_name_global_q_d(&d, n0, full_names, false, filter)
    }
    /// `unresolveNameGlobalAvoidingLocals n₀ fullNames`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.unresolveNameGlobalAvoidingLocals", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9), red_arg_boxed)]
    pub fn unresolve_name_global_avoiding_locals(
        inst_monad: Monad<Obj>,
        inst_res: MonadResolveName<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst_log: MonadLog<Obj>,
        inst_ctx: AddMessageContext<Obj>,
        inst_lctx: MonadLCtx<Obj>,
        n0: Name,
        full_names: bool,
    ) -> Obj {
        let d = dicts(
            inst_monad, inst_res, inst_env, inst_opts, inst_log, inst_ctx,
        );
        let filter = avoiding_locals_filter(&d, inst_lctx);
        let x = unresolve_name_global_q_d(&d, n0.clone(), full_names, false, filter);
        get_d(&d, x, n0)
    }
}

// ----- `builtin_initialize aliasExtension …` (its `initFn` and lambdas) -----

lean_obj::import! {
    pap fn alias_add_entry_pap() -> Closure = "l_Lean_addAliasEntry" / 2;
    pap fn alias_add_imported_pap() -> Closure =
        "l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed" / 1;
    pap fn alias_to_array_pap() -> Closure =
        "l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_" / 1;
}

/// `builtin_initialize aliasExtension : SimplePersistentEnvExtension AliasEntry AliasState ←
/// registerSimplePersistentEnvExtension { addEntryFn := addAliasEntry, addImportedFn := fun es =>
/// mkStateFromImportedEntries addAliasEntry {} es |>.switch }`: its `initFn`, the descriptor's
/// defaults spelled out (`name := decl_name%`, `toArrayFn := fun es => es.toArray`, no
/// `exportEntriesFnEx?` or `replay?`, `asyncMode := .mainOnly`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.ResolveName.0.Lean.initFn._@.Lean.ResolveName.1437735408._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_alias_extension() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::{OptionApi as _, init::prelude::InhabitedApi as _};
    let name = lean_obj::Shared::new(crate::core::rt::names::name(&["Lean", "aliasExtension"]))
        .into_inner();
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk::<Obj, Obj>(
        name,
        alias_add_entry_pap().into_obj(),
        alias_add_imported_pap().into_obj(),
        alias_to_array_pap().into_obj(),
        LOption::none(),
        AsyncMode::main_only(),
        LOption::none(),
    );
    let inh = lean_types::init::prelude::Inhabited::<Obj>::mk(ALIAS_DEFAULT.get().clone());
    crate::env::env_extension::register_simple_persistent_env_extension(
        &lean_obj::Shared::new(inh).into_inner(),
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(Value::into_obj)
}

/// `aliasExtension`'s `toArrayFn := fun es => es.toArray` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.ResolveName.0.Lean.initFn._lam_0._@.Lean.ResolveName.1437735408._hygCtx._hyg.2"
)]
pub fn alias_extension_lam_0(es: Obj) -> Obj {
    LArray::<Obj>::from_iter(List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// `aliasExtension`'s `addImportedFn := fun es => mkStateFromImportedEntries addAliasEntry {} es
/// |>.switch` (`_lam_1`): every module's entries added to the empty map, then stage 2.
#[lean_obj::lean_export(
    "_private.Lean.ResolveName.0.Lean.initFn._lam_1._@.Lean.ResolveName.1437735408._hygCtx._hyg.2",
    boxed
)]
pub fn alias_extension_lam_1(es: &Obj) -> Obj {
    let es = LArray::<LArray<Prod<Name, Name>>>::cast_ref(es);
    let s = es.iter().fold(AliasState::empty(), |s, mod_entries| {
        mod_entries
            .iter()
            .fold(s, |s, e| add_alias_entry(s, e.clone()))
    });
    s.switch().into_obj()
}

/// The monad-generic declarations over the scope, run directly on a `CoreM`-based handle.
pub mod direct;
