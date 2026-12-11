//! Lean/ResolveName.lean: reserved names, the aliases of `export`, and the pure global and
//! namespace resolution (`ResolveName.resolveGlobalName`, `ResolveName.resolveNamespace`). The
//! monadic front ends (`resolveGlobalConst*`, `ensureNonAmbiguous`, `unresolveNameGlobal`) and
//! `getRevAliases` (a fold in hash-map order, used by the pretty printer only) stay Lean's.

use crate::env_extension::{is_tagged, simple_state_ref};
use crate::environment::{contains, contains_on_branch};
use lean_calls::init::meta::defs::replace_prefix;
use lean_calls::init::prelude::{extract_macro_scopes, name_append, review};
use lean_calls::lean::modifiers::{PROTECTED_EXT, mk_private_name};

use lean_calls::lean::private_name::mk_private_name_core;
use lean_calls::lean::resolve_name::{ALIAS_EXTENSION, RESERVED_NAME_PREDICATES_EXT};
use lean_containers::SMapExt;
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
use slean_data::data::name::{is_atomic, is_prefix_of};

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
pub fn is_reserved_name(env: LeanEnvironment, n: Name) -> bool {
    reserved(&env, &n)
}
pub(crate) fn reserved(env: &LeanEnvironment, n: &Name) -> bool {
    let ext = EnvExtension::<Obj>::cast_ref(RESERVED_NAME_PREDICATES_EXT.get().as_obj());
    let mode = ext.async_mode().clone();
    let ps = crate::environment::env_state_ref(
        || PREDICATES_DEFAULT.get().clone(),
        ext,
        env,
        &mode,
        &Name::anonymous(),
        false,
    );
    LArray::<Obj>::cast_ref(&ps).iter().any(|p| {
        Closure::cast_ref(p)
            .apply2(env.clone().into_obj(), n.clone().into_obj())
            .unbox()
            == Some(1)
    })
}

/// `addAliasEntry s e`: `e.2` joins the aliases of `e.1` unless already there.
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
    let ext = ALIAS_EXTENSION.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    let inst = Inhabited::mk(ALIAS_DEFAULT.get().clone());
    AliasState::from_obj(simple_state_ref(inst, ext, env, &mode, &Name::anonymous()))
}
/// `getAliasState env`.
pub fn get_alias_state(env: LeanEnvironment) -> AliasState {
    alias_state(&env)
}
fn is_protected(env: &LeanEnvironment, n: &Name) -> bool {
    let ext = PROTECTED_EXT.get();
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
pub fn get_aliases(env: LeanEnvironment, a: &Name, skip_protected: bool) -> List<Name> {
    List::from_vec(aliases(&env, a, skip_protected))
}

// ----- Global name resolution -----

/// `containsDeclOrReserved env declName`, without blocking when it can.
fn contains_decl_or_reserved(env: &LeanEnvironment, n: &Name) -> bool {
    contains_on_branch(env, n) || reserved(env, n) || contains(env.clone(), n.clone(), true)
}
/// `backward.privateInPublic`.
static PRIVATE_IN_PUBLIC: LeanLazy<Name> =
    LeanLazy::new(|| slean_data::vocab::closed::mk_name("backward.privateInPublic"));
fn resolve_private_name(env: &LeanEnvironment, opts: &Options, n: &Name) -> Option<Name> {
    if env.is_exporting()
        && !slean_data::data::options::get_bool(opts, PRIVATE_IN_PUBLIC.get(), false)
    {
        return None;
    }
    let prv = mk_private_name(env, n.clone());
    if contains_decl_or_reserved(env, &prv) {
        return Some(prv);
    }
    let header = crate::environment::header(env);
    if !header.is_module() {
        return None;
    }
    header.import_all_modules().iter().find_map(|i| {
        let c = mk_private_name_core(i.to_import().module().clone(), n.clone());
        contains_decl_or_reserved(env, &c).then_some(c)
    })
}
fn resolve_qualified_name(
    env: &LeanEnvironment,
    opts: &Options,
    ns: &Name,
    id: &Name,
) -> Vec<Name> {
    let resolved = name_append(ns.clone(), id.clone());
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
    let resolved = replace_prefix(id.clone(), ROOT_NAMESPACE.get(), &Name::anonymous());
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
                    let candidate = replace_prefix(id.clone(), opened, target);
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
/// `ResolveName.resolveGlobalName env opts ns openDecls id`.
pub fn resolve_global_name(
    env: LeanEnvironment,
    opts: &Options,
    ns: Name,
    open_decls: List<OpenDecl>,
    id: Name,
) -> List<Prod<Name, List<LString>>> {
    let view = extract_macro_scopes(id);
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
        let id = review(view.clone().with_name(cur.clone()));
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
    crate::namespace::is_namespace_ref(env, n)
}
fn using_scope(env: &LeanEnvironment, n: &Name, ns: &Name) -> Option<Name> {
    let mut ns = ns.clone();
    loop {
        match ns.view() {
            NameView::Str { pre, .. } => {
                let c = name_append(ns.clone(), n.clone());
                if is_namespace(env, &c) {
                    return Some(c);
                }
                ns = pre.clone();
            }
            NameView::Anonymous => {
                let n = replace_prefix(n.clone(), ROOT_NAMESPACE.get(), &Name::anonymous());
                return is_namespace(env, &n).then_some(n);
            }
            // `unreachable!` on a numeric component: the original panics with its message.
            _ => {
                return crate::exports::lean_resolvename::originals::resolve_namespace_using_scope_q(
                    env.clone(),
                    n.clone(),
                    ns.clone(),
                )
                .get()
                .cloned();
            }
        }
    }
}
/// `ResolveName.resolveNamespaceUsingScope? env n ns`.
pub fn resolve_namespace_using_scope_q(env: LeanEnvironment, n: Name, ns: Name) -> LOption<Name> {
    LOption::from_option(using_scope(&env, &n, &ns))
}
fn using_open_decls(env: &LeanEnvironment, n: &Name, decls: &List<OpenDecl>) -> Vec<Name> {
    decls
        .iter()
        .filter_map(|d| match d.view() {
            OpenDeclView::Simple { ns, except } => {
                let c = name_append(ns.clone(), n.clone());
                (is_namespace(env, &c) && !except.iter().any(|x| x == n)).then_some(c)
            }
            _ => None,
        })
        .collect()
}
/// `ResolveName.resolveNamespaceUsingOpenDecls env n openDecls`.
pub fn resolve_namespace_using_open_decls(
    env: LeanEnvironment,
    n: Name,
    decls: List<OpenDecl>,
) -> List<Name> {
    List::from_vec(using_open_decls(&env, &n, &decls))
}
/// `ResolveName.resolveNamespace env ns openDecls id`.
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
pub fn get_rev_aliases(env: LeanEnvironment, e: Name) -> List<Name> {
    let e = &e;
    use lean_containers::{HashMapExt, PersistentHashMapExt};
    use lean_types::lean::data::s_map::SMapApi;
    type Map2 = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, List<Name>>;
    let st = alias_state(&env);
    let step = |acc: List<Name>, a: &Name, es: &List<Name>| {
        if es.iter().any(|x| lean_calls::init::prelude::name_beq(x, e)) {
            List::cons(a.clone(), acc)
        } else {
            acc
        }
    };
    let acc = st.map1().fold(List::nil(), step);
    Map2::cast_ref(st.map2()).foldl(acc, step)
}

/// `registerReservedNamePredicate p`: appended to `reservedNamePredicatesRef`, only during
/// initialization (otherwise reported by the original).
pub fn register_reserved_name_predicate(
    p: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    if !lean_calls::lean::importing_flag::initializing() {
        return crate::exports::lean_resolvename::originals::register_reserved_name_predicate(p)
            .map_err(|e| lean_types::init::system::io_error::Error::from_obj(e.into_obj()));
    }
    let r = lean_obj::monad::LeanRef::new(
        lean_calls::lean::resolve_name::RESERVED_NAME_PREDICATES_REF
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
pub fn add_alias(env: LeanEnvironment, a: Name, e: Name) -> LeanEnvironment {
    use lean_types::lean::environment::{WriteLog, WriteLogApi};
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ALIAS_EXTENSION.get());
    let mode = ext.to_env_extension().async_mode().clone();
    crate::environment::add_entry(
        ext.clone(),
        env,
        lean_types::Prod::new(a, e).into_obj(),
        &mode,
        Name::anonymous(),
        WriteLog::missing(),
    )
}

/// The compiled entries of the private helpers above (Lean/ResolveName.lean).
pub mod exports {
    use super::*;
    use lean_types::lean::local_context::LocalDecl;

    /// `containsDeclOrReserved env declName`.
    pub fn contains_decl_or_reserved_e(env: LeanEnvironment, n: Name) -> bool {
        contains_decl_or_reserved(&env, &n)
    }
    /// `resolvePrivateName env opts declName`.
    pub fn resolve_private_name_e(
        env: LeanEnvironment,
        opts: &Options,
        n: Name,
    ) -> lean_types::Option<Name> {
        lean_types::Option::from_option(resolve_private_name(&env, opts, &n))
    }
    /// `resolveQualifiedName env opts ns id`.
    pub fn resolve_qualified_name_e(
        env: LeanEnvironment,
        opts: &Options,
        ns: Name,
        id: Name,
    ) -> List<Name> {
        List::from_vec(resolve_qualified_name(&env, opts, &ns, &id))
    }
    /// `resolveUsingNamespace env opts id ns`.
    pub fn resolve_using_namespace_e(
        env: LeanEnvironment,
        opts: &Options,
        id: Name,
        ns: Name,
    ) -> List<Name> {
        List::from_vec(resolve_using_namespace(&env, opts, &id, &ns))
    }
    /// `resolveExact env opts id`.
    pub fn resolve_exact_e(
        env: LeanEnvironment,
        opts: &Options,
        id: Name,
    ) -> lean_types::Option<Name> {
        lean_types::Option::from_option(resolve_exact(&env, opts, &id))
    }
    /// `resolveOpenDecls env opts id openDecls resolvedIds`.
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
    pub fn resolve_local_name_go(
        local_decl: LocalDecl,
        given: MacroScopesView,
        full_decl_name: &Name,
        ns: Name,
    ) -> lean_types::Option<LocalDecl> {
        let mut ns = ns;
        loop {
            let name = name_append(ns.clone(), given.name().clone());
            if review(given.clone().with_name(name)) == *full_decl_name {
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
        lean_calls::lean::message::string_to_message_data(LString::new(s))
    }

    /// `throwReservedNameNotAvailable declName reservedName`.
    pub fn throw_reserved_name_not_available(
        inst_monad: Monad<Obj>,
        inst_error: MonadError<Obj>,
        decl_name: Name,
        reserved_name: Name,
    ) -> Obj {
        let of_const = slean_data::vocab::message_format::of_const_name_port;
        let m = MessageData::compose(text("failed to declare `"), of_const(decl_name, false));
        let m = MessageData::compose(m, text("` because `"));
        let m = MessageData::compose(m, of_const(reserved_name, true));
        let m = MessageData::compose(m, text("` has already been declared"));
        lean_calls::lean::exception::throw_error::<Obj>(inst_monad, inst_error, m)
    }

    /// `ensureReservedNameAvailable declName suffix`: throws when `declName ++ suffix` exists.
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
