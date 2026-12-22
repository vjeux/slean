//! `unresolveNameGlobalAvoidingLocals?` (src/Lean/ResolveName.lean) for the delaborator, computed
//! directly instead of through `MetaM`'s dictionaries, with the global facts it reads kept across
//! delaborations.
//!
//! `delabConst` asks for every constant it prints. The answer tries the reverse aliases of the
//! constant, then every suffix of its name, through `resolveGlobalName` (which tries every
//! namespace and open declaration) and, for a suffix that resolves to the constant alone, through
//! `resolveLocalName`. `resolveGlobalName`, `getRevAliases` and the local check read nothing but the
//! environment, the options, the current namespace, the open declarations and the local context,
//! and change nothing (`unresolveNameGlobal?` resolves with `enableLog := false`). So the answers of
//! `resolveGlobalName` and `getRevAliases` are kept for as long as those four objects stay the same
//! (a command printing many terms asks the same questions for each), and only the local check
//! runs on each call.
//!
//! With no auxiliary declaration (`let rec`/`where` functions being defined) in the local
//! context, `resolveLocalName n` finds a declaration exactly when one of the names it looks up is
//! some declaration's user name: `n`, then each prefix while the name ends with a string, the
//! first prefix that does not included (the `globalDeclFound` flag it threads only decides whether
//! auxiliary declarations are skipped). A local context with an auxiliary declaration takes the
//! dictionary path (`unresolve_avoiding_locals` answers `None`).
//!
//! The global facts hold a reference to each of their four objects, so no address in their key
//! can name another object while they live. They outlive the delaboration that made them, so they
//! are a [`Kept`]: once `Environment.freeRegions` has unmapped regions, facts made before are
//! forgotten, never released, their objects possibly lying in the unmapped memory (spec 003 FR17;
//! released at the thread's exit, they crashed `leanchecker --fresh` on a rejected declaration).

use lean_obj::{LString, Obj, Value};
use lean_types::derive::{BEq, Hashable};
use lean_types::init::prelude::{MacroScopesViewApi as _, Name, NameApi as _, NameView};
use lean_types::lean::data::open_decl::OpenDecl;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::local_context::{LocalContext, LocalContextApi as _, LocalDecl};
use lean_types::{List, ListApi as _, OptionApi as _, ProdApi as _};
use rustc_hash::FxHashMap;
use slean_rt::containers::PersistentArrayExt as _;
use slean_rt::containers::regions::Kept;
use std::cell::RefCell;

/// A name as a hash-map key: Lean's hash and structural equality.
#[derive(Clone)]
struct Key(Name);

impl std::hash::Hash for Key {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(Hashable::hash(&self.0));
    }
}

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        self.0.beq(&other.0)
    }
}

impl Eq for Key {}

/// What `resolveGlobalName` and `getRevAliases` answered under one environment, options, current
/// namespace and open declarations.
struct Globals {
    /// The four objects, alive while the facts are.
    keep: [Obj; 4],
    env: LeanEnvironment,
    opts: Options,
    ns: Name,
    open_decls: List<OpenDecl>,
    /// `resolveGlobalName id`'s only constant, by `id` (`None` when it gives none or several).
    unique: FxHashMap<Key, Option<Name>>,
    /// `getRevAliases env n₀`, by `n₀`.
    rev_aliases: FxHashMap<Key, Vec<Name>>,
}

impl Globals {
    fn new(env: &LeanEnvironment, opts: &Options, ns: &Name, open_decls: &List<OpenDecl>) -> Self {
        Globals {
            keep: [
                env.clone().into_obj(),
                opts.clone().into_obj(),
                ns.clone().into_obj(),
                open_decls.clone().into_obj(),
            ],
            env: env.clone(),
            opts: opts.clone(),
            ns: ns.clone(),
            open_decls: open_decls.clone(),
            unique: FxHashMap::default(),
            rev_aliases: FxHashMap::default(),
        }
    }

    fn same(&self, objs: &[&Obj; 4]) -> bool {
        self.keep
            .iter()
            .zip(objs)
            .all(|(a, b)| lean_obj::ffi::as_raw(a) == lean_obj::ffi::as_raw(*b))
    }

    /// `match resolveGlobalName id with | [(c, _)] => some c | _ => none`.
    fn unique_constant(&mut self, id: &Name) -> Option<Name> {
        if let Some(c) = self.unique.get(&Key(id.clone())) {
            return c.clone();
        }
        let rs = crate::env::resolve_name::resolve_global_name(
            self.env.clone(),
            &self.opts,
            self.ns.clone(),
            self.open_decls.clone(),
            id.clone(),
        );
        let mut it = rs.iter();
        let c = match (it.next(), it.next()) {
            (Some(r), None) => Some(r.fst().clone()),
            _ => None,
        };
        self.unique.insert(Key(id.clone()), c.clone());
        c
    }

    /// `getRevAliases env n₀`, in order.
    fn rev_aliases(&mut self, n0: &Name) -> Vec<Name> {
        if let Some(a) = self.rev_aliases.get(&Key(n0.clone())) {
            return a.clone();
        }
        let a: Vec<Name> = crate::env::resolve_name::get_rev_aliases(self.env.clone(), n0.clone())
            .iter()
            .cloned()
            .collect();
        self.rev_aliases.insert(Key(n0.clone()), a.clone());
        a
    }
}

use slean_base::session_cache::Fresh as _;
slean_base::session_cache! {
    static GLOBALS: RefCell<Kept<Globals>> = const { RefCell::new(Kept::empty()) };
}

/// spec 010 FR24: releases this thread's [`GLOBALS`], which hold the environment they were made
/// for, as a task manager worker goes idle: a worker otherwise kept the last environment it
/// unresolved names in (a session's, past the session, spec 044 OQ2).
fn release_globals() {
    let old = GLOBALS
        .try_with_fresh(|g| g.try_borrow_mut().ok().map(|mut g| g.take()))
        .ok()
        .flatten();
    // released outside the borrow (`take` forgot stale facts)
    drop(old);
}

/// The user names of the local context's declarations, or `None` when one of them is an auxiliary
/// declaration.
fn local_user_names(lctx: &LocalContext) -> Option<Vec<Name>> {
    use crate::data::vocab::local_context as ld;
    lctx.decls().foldl(Some(Vec::new()), |acc, d| {
        let mut names = acc?;
        if let Some(d) = d.get() {
            let d: &LocalDecl = d;
            if ld::is_aux_decl(d) {
                return None;
            }
            names.push(ld::user_name(d));
        }
        Some(names)
    })
}

/// `(resolveLocalName n).isNone` over a local context without auxiliary declarations, whose user
/// names are `names`: no name the loop looks up is one of them.
fn no_local(names: &[Name], n: &Name) -> bool {
    if names.is_empty() {
        return true;
    }
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(n.clone());
    let mut cur = view.name().clone();
    loop {
        let given = slean_init::core_data::init::prelude::macro_scopes_view_review(
            view.clone().with_name(cur.clone()),
        );
        if names.iter().any(|u| u.beq(&given)) {
            return false;
        }
        match cur.view() {
            NameView::Str { pre, .. } => {
                let pre = pre.clone();
                cur = pre;
            }
            _ => return true,
        }
    }
}

/// `unresolveNameGlobalAvoidingLocals? n₀ fullNames` (with `allowHorizAliases := false`) under the
/// environment, options, current namespace, open declarations and local context given; `None` when
/// the local context has an auxiliary declaration (the caller asks `MetaM`).
pub fn unresolve_avoiding_locals(
    env: &LeanEnvironment,
    opts: &Options,
    ns: &Name,
    open_decls: &List<OpenDecl>,
    lctx: &LocalContext,
    n0: &Name,
    full_names: bool,
) -> Option<lean_types::Option<Name>> {
    let names = local_user_names(lctx)?;
    let objs = [
        env.as_obj(),
        opts.as_obj(),
        ns.as_obj(),
        open_decls.as_obj(),
    ];
    let stale = GLOBALS.with_fresh(|g| {
        static IDLE: crate::sync::Once = crate::sync::Once::new();
        IDLE.call_once(|| slean_rt::task::on_worker_idle(release_globals));
        let mut g = g.borrow_mut();
        match g.get() {
            Some(gl) if gl.same(&objs) => None,
            _ => Some(g.replace(Globals::new(env, opts, ns, open_decls))),
        }
    });
    // the replaced facts are released (or forgotten) outside the borrow
    drop(stale);
    let answer = GLOBALS.with_fresh(|g| {
        let mut g = g.borrow_mut();
        g.get_mut()
            .map(|g| unresolve_name_global_q(g, &names, n0, full_names))
    });
    // forgotten since it was set (regions unmapped meanwhile): facts made for this call only
    let answer = answer.unwrap_or_else(|| {
        let mut g = Globals::new(env, opts, ns, open_decls);
        unresolve_name_global_q(&mut g, &names, n0, full_names)
    });
    Some(lean_types::Option::from_option(answer))
}

/// `unresolveNameGlobal? n₀ fullNames (filter := fun n => (resolveLocalName n).isNone)`.
fn unresolve_name_global_q(
    g: &mut Globals,
    names: &[Name],
    n0: &Name,
    full_names: bool,
) -> Option<Name> {
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(n0.clone());
    // `n₁`: the name without any private prefix or macro scopes
    let n1 = crate::core::private_name::private_to_user_name(view.name().clone());
    let root = || Name::str(Name::anonymous(), LString::new("_root_"));
    // `tryResolve view? n`
    let try_resolve = |g: &mut Globals, with_view: bool, n: Name| -> Option<Name> {
        let n2 = if with_view {
            slean_init::core_data::init::prelude::macro_scopes_view_review(
                view.clone().with_name(n),
            )
        } else {
            n
        };
        let c = g.unique_constant(&n2)?;
        (c.beq(n0) && no_local(names, &n2)).then_some(n2)
    };
    if full_names {
        // prefer `n₀` without `_root_`, adding it when needed
        return try_resolve(g, true, n1.clone()).or_else(|| {
            try_resolve(
                g,
                true,
                slean_init::core_data::init::prelude::name_append(root(), n1),
            )
        });
    }
    // `unresolveNameCore view? n`: the first suffix of `n` that `tryResolve` accepts
    let unresolve_core = |g: &mut Globals, with_view: bool, n: Name| -> Option<Name> {
        if slean_init::core_data::init::prelude::name_has_macro_scopes(&n) {
            return None;
        }
        let n = crate::core::private_name::private_to_user_name(n);
        let mut candidate = Name::anonymous();
        for cmpt in crate::data::data::name::components_rev(n).iter() {
            candidate = slean_init::core_data::init::prelude::name_append_core(cmpt, candidate);
            if let Some(r) = try_resolve(g, with_view, candidate.clone()) {
                return Some(r);
            }
        }
        None
    };
    // aliases first (no macro scopes of `n₀` on them), only those from a parent namespace of `n₁`
    let n1_prefix = crate::data::data::name::get_prefix(&n1);
    for a in g.rev_aliases(n0) {
        let a_prefix = crate::data::data::name::get_prefix(&a);
        if !crate::data::data::name::is_prefix_of(&a_prefix, &n1_prefix) {
            continue;
        }
        if let Some(r) = unresolve_core(g, false, a) {
            return Some(r);
        }
    }
    unresolve_core(
        g,
        true,
        slean_init::core_data::init::prelude::name_append(root(), n1),
    )
}
