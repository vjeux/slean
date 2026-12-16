//! The monad-generic declarations of Lean v4.36.0's `src/Lean/ResolveName.lean` (Copyright
//! Microsoft Corporation, Apache 2.0) that read the resolution scope (`resolveGlobalName`,
//! `resolveLocalName` and `unresolveNameGlobal?` with the declarations over them), run directly on
//! a `CoreM`-based handle ([`TraceM`]: `CoreM`, `MetaM` and the stacks over `MetaM`) instead of on
//! instance dictionaries (PLAN Phase 1 #5). `getEnv`, `getOptions`, `getCurrNamespace` and
//! `getOpenDecls` read the `CoreM` state and context, as these monads' instances (lifted from
//! `CoreM`) do; `MonadLCtx` is the local context the caller passes; `checkPrivateInPublic`'s
//! warning goes through slean-core's log. The ones that throw take the monad's
//! `AddErrorMessageContext.add` ([`AddErrorContext`]; `CoreM`'s and `MetaM`'s is slean-core's
//! `monad_env::default_add`, `TermElabM`'s adds the macro stack).

use crate::core::rt::core_m::CoreResult;
pub use crate::core::rt::monad_env::AddErrorContext;
use crate::core::rt::trace::{MetaStack, TraceM};
use crate::data::data::name::{components_rev, get_prefix, is_prefix_of};
use crate::data::vocab::local_context as ld;
use lean_calls::init::prelude::{extract_macro_scopes, has_macro_scopes, name_append, review};
use lean_obj::{LString, Value};
use lean_types::init::prelude::{
    MacroScopesView, Name, NameView, PreresolvedView, Syntax, SyntaxView,
};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
use lean_types::lean::environment::LeanEnvironmentApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::{LocalContext, LocalContextApi as _, LocalDecl};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// One resolution result: the declaration's name and the remaining components (field names).
pub type Resolution = Prod<Name, List<LString>>;

/// `resolveGlobalName id enableLog`: `ResolveName.resolveGlobalName` over the environment, the
/// options, the current namespace and the open declarations; when `enableLog` holds and the
/// environment is exporting, `checkPrivateInPublic` on the first private result.
pub fn resolve_global_name<'a, H: TraceM<'a>>(
    h: &mut H,
    id: &Name,
    enable_log: bool,
) -> CoreResult<List<Resolution>> {
    resolve_global_name_at(h, None, id, enable_log)
}

/// [`resolve_global_name`] under `withRef r` (its warning logged at `r`) when `r` is given.
fn resolve_global_name_at<'a, H: TraceM<'a>>(
    h: &mut H,
    r: Option<&Syntax>,
    id: &Name,
    enable_log: bool,
) -> CoreResult<List<Resolution>> {
    let core = h.trace_core();
    let env = core.with_state(|s| s.env().clone());
    let core_ctx = core.ctx().clone();
    let opts = crate::env::core_m_ops::checked_options(&core_ctx);
    let res = super::resolve_global_name(
        env.clone(),
        &opts,
        core_ctx.to_cold().curr_namespace().clone(),
        core_ctx.to_cold().open_decls().clone(),
        id.clone(),
    );
    if enable_log && env.is_exporting() {
        if let Some(prv) = res
            .iter()
            .find(|p| crate::core::private_name::is_private_name(p.fst()))
        {
            let prv = prv.fst().clone();
            match r {
                Some(r) => crate::core::rt::monad_env::check_private_in_public_at(h, r, &prv)?,
                None => crate::core::rt::monad_env::check_private_in_public(h, &prv)?,
            }
        }
    }
    Ok(res)
}

/// `resolveLocalName n` with `lctx` as the `MonadLCtx`: the local declaration `n` (or a prefix of
/// it, the rest as field projections) names, searching the local context backwards. Auxiliary
/// declarations of recursive definitions match by their full names first (`matchAuxRecDecl?`),
/// exactly by user name second; once a prefix resolves to a global declaration, auxiliary
/// declarations are skipped for longer projection chains.
pub fn resolve_local_name_in<'a, H: TraceM<'a>>(
    h: &mut H,
    lctx: &LocalContext,
    n: Name,
) -> CoreResult<LOption<Prod<Expr, List<LString>>>> {
    use lean_calls::init::prelude::review as review_view;
    use lean_containers::tree_map::TreeMapExt as _;
    let aux = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::cast_ref(
        lctx.aux_decl_to_full_name(),
    )
    .clone();
    let curr_ns = h.trace_core().ctx().to_cold().curr_namespace().clone();
    let view = extract_macro_scopes(n);
    let decls = lctx.decls().clone();
    // `matchAuxRecDecl? localDecl fullDeclName givenNameView`
    let match_aux_rec = |d: &LocalDecl, full: Name, given: &MacroScopesView| -> bool {
        let full_view = extract_macro_scopes(full);
        let user = crate::core::private_name::private_to_user_name_q(full_view.name().clone())
            .get()
            .cloned()
            .unwrap_or_else(|| full_view.name().clone());
        let full_view = full_view.with_name(user);
        let full_name = review_view(full_view.clone());
        if is_prefix_of(&curr_ns, &full_name) {
            let local_view = extract_macro_scopes(ld::user_name(d));
            crate::data::data::name_map::basic::macro_scopes_view_is_suffix_of(&local_view, given)
                && crate::data::data::name_map::basic::macro_scopes_view_is_suffix_of(
                    given, &full_view,
                )
        } else {
            super::exports::resolve_local_name_go(
                d.clone(),
                given.clone(),
                &full_name,
                curr_ns.clone(),
            )
            .get()
            .is_some()
        }
    };
    // `findLocalDecl? givenNameView skipAuxDecl`: `lctx.decls.findSomeRev?`, walking the
    // declarations in place (a lookup and a clone per index made a 2000-binder signature 3x
    // slower than Lean).
    let find_local_decl = |given: &MacroScopesView, skip_aux: bool| {
        let given_name = review_view(given.clone());
        let found = crate::data::data::persistent_array::find_map_rev_ref(&decls, &mut |o| {
            let d: &LocalDecl = o.get()?;
            let hit = if ld::is_aux_decl(d) {
                if skip_aux {
                    false
                } else {
                    let fvar = Name::from_obj(ld::fvar_id(d).into_obj());
                    match aux.get(lean_containers::name::quick_cmp, &fvar).cloned() {
                        Some(full) => match_aux_rec(d, full, given),
                        None => ld::user_name(d) == given_name,
                    }
                }
            } else {
                ld::user_name(d) == given_name
            };
            hit.then(|| d.clone())
        });
        if found.is_some() || skip_aux {
            return found;
        }
        // Auxiliary declarations again, matched exactly by the given name.
        crate::data::data::persistent_array::find_map_rev_ref(&decls, &mut |o| {
            let d: &LocalDecl = o.get()?;
            (ld::is_aux_decl(d) && ld::user_name(d) == given_name).then(|| d.clone())
        })
    };
    slean_version::if_else_ge_4_37!({ {
    // v4.37's `loop n projs auxDecl?`: the prefixes of `n` from the longest, the removed components
    // collected as projections. At each prefix the latest matching local declaration wins: an
    // ordinary one outright, while an auxiliary one (a global declaration still being defined) is
    // kept (the longest prefix's) and competes with the globals: a global resolution of the whole
    // name that leaves fewer projections wins, and the answer is none (#3079, #1850 reworked;
    // v4.36's `globalDeclFound` skipping below).
    let mut cur = view.name().clone();
    let mut projs: Vec<LString> = Vec::new();
    let mut aux_decl: Option<(LocalDecl, Vec<LString>)> = None;
    loop {
        let given = view.clone().with_name(cur.clone());
        if let Some(d) = find_local_decl(&given, false) {
            if !ld::is_aux_decl(&d) {
                let e = crate::data::vocab::expr::mk_fvar(ld::fvar_id(&d));
                return Ok(LOption::some(Prod::new(e, List::from_vec(projs))));
            }
            if aux_decl.is_none() {
                aux_decl = Some((d, projs.clone()));
            }
        }
        match cur.view() {
            NameView::Str { pre, str } => {
                let (pre, s) = (pre.clone(), str.clone());
                projs.insert(0, s);
                cur = pre;
            }
            _ => break,
        }
    }
    let Some((d, projs)) = aux_decl else {
        return Ok(LOption::none());
    };
    if !projs.is_empty() {
        // A global prefix is longer than the auxiliary declaration's iff it leaves fewer projections.
        let r = resolve_global_name(h, &review_view(view.clone()), false)?;
        if r.iter().any(|p| p.snd().iter().count() < projs.len()) {
            return Ok(LOption::none());
        }
    }
    let e = crate::data::vocab::expr::mk_fvar(ld::fvar_id(&d));
    Ok(LOption::some(Prod::new(e, List::from_vec(projs))))
    } } else { {
    // `loop n projs globalDeclFound`. `globalDeclFound` only decides `skipAuxDecl`, and skipping
    // changes `findLocalDecl?`'s answer only when, not skipping, it answers an auxiliary
    // declaration (otherwise both answer the latest matching ordinary declaration, or none). So
    // the global resolutions Lean runs for each tried prefix (`resolveGlobalName (enableLog :=
    // false)`, which reads and logs nothing else) wait in `pending` until such an answer needs
    // the flag, and then run in Lean's order up to the first that finds a declaration. In a body
    // with no matching auxiliary declaration none runs: each was one global resolution per
    // identifier prefix, the bulk of cedar-spec's `Cedar.Thm.Ext.Datetime.Lemmas` (22 `import
    // all`s multiply every resolution's private-name candidates).
    let mut cur = view.name().clone();
    let mut projs: Vec<LString> = Vec::new();
    let mut global_decl_found = false;
    let mut pending: Vec<Name> = Vec::new();
    loop {
        let given = view.clone().with_name(cur.clone());
        let mut found = find_local_decl(&given, false);
        if !projs.is_empty() && found.as_ref().is_some_and(ld::is_aux_decl) {
            for p in pending.drain(..) {
                if global_decl_found {
                    break;
                }
                let r = resolve_global_name(h, &p, false)?;
                global_decl_found = r.iter().any(|p| p.snd().iter().next().is_none());
            }
            pending.clear();
            if global_decl_found {
                found = find_local_decl(&given, true);
            }
        }
        if let Some(d) = found {
            let e = crate::data::vocab::expr::mk_fvar(ld::fvar_id(&d));
            return Ok(LOption::some(Prod::new(e, List::from_vec(projs))));
        }
        let (pre, s) = match cur.view() {
            NameView::Str { pre, str } => (pre.clone(), str.clone()),
            _ => return Ok(LOption::none()),
        };
        if !global_decl_found {
            pending.push(review_view(given));
        }
        projs.insert(0, s);
        cur = pre;
    }
    } })
}

/// `unresolveNameGlobal?`'s `filter`: a predicate the unresolved name must also satisfy.
pub type Filter<'f, H> = &'f mut dyn FnMut(&mut H, &Name) -> CoreResult<bool>;

/// `_root_ ++ n`.
fn root_namespace_append(n: &Name) -> Name {
    name_append(super::ROOT_NAMESPACE.get().clone(), n.clone())
}

/// `unresolveNameGlobal?.tryResolve view? n`: `n` with `view?`'s macro scopes, when it resolves
/// (`resolveGlobalName (enableLog := false)`) to exactly `n₀` and passes `filter`.
fn try_resolve<'a, H: TraceM<'a>>(
    h: &mut H,
    n0: &Name,
    filter: Filter<'_, H>,
    view: Option<&MacroScopesView>,
    n: Name,
) -> CoreResult<Option<Name>> {
    let n2 = match view {
        Some(v) => review(v.clone().with_name(n)),
        None => n,
    };
    let rs = resolve_global_name(h, &n2, false)?;
    let mut it = rs.iter();
    let (Some(p), None) = (it.next(), it.next()) else {
        return Ok(None);
    };
    if p.fst() != n0 || !filter(h, &n2)? {
        return Ok(None);
    }
    Ok(Some(n2))
}

/// `unresolveNameGlobal?.unresolveNameCore view? n`: the shortest suffix of `n` (its private
/// prefix dropped) that `tryResolve` accepts; none for a name with macro scopes.
fn unresolve_name_core<'a, H: TraceM<'a>>(
    h: &mut H,
    n0: &Name,
    filter: Filter<'_, H>,
    view: Option<&MacroScopesView>,
    n: Name,
) -> CoreResult<Option<Name>> {
    if has_macro_scopes(&n) {
        return Ok(None);
    }
    let n = crate::core::private_name::private_to_user_name(n);
    let mut candidate = Name::anonymous();
    for c in components_rev(n).iter() {
        candidate = slean_init::core_data::init::prelude::name_append_core(c, candidate);
        if let Some(r) = try_resolve(h, n0, &mut *filter, view, candidate.clone())? {
            return Ok(Some(r));
        }
    }
    Ok(None)
}

/// `unresolveNameGlobal? n₀ fullNames allowHorizAliases filter`: a name that resolves to `n₀`
/// alone. With `fullNames`, `n₀` (its private prefix dropped, its macro scopes kept), else
/// `_root_.n₀`. Otherwise the shortest suffix of an alias of `n₀` (only the aliases in a parent
/// namespace of `n₀` unless `allowHorizAliases`), else of `_root_.n₀`.
pub fn unresolve_name_global_q<'a, H: TraceM<'a>>(
    h: &mut H,
    n0: &Name,
    full_names: bool,
    allow_horiz_aliases: bool,
    filter: Filter<'_, H>,
) -> CoreResult<Option<Name>> {
    let view = extract_macro_scopes(n0.clone());
    let n1 = crate::core::private_name::private_to_user_name(view.name().clone());
    if full_names {
        if let Some(r) = try_resolve(h, n0, &mut *filter, Some(&view), n1.clone())? {
            return Ok(Some(r));
        }
        return try_resolve(h, n0, filter, Some(&view), root_namespace_append(&n1));
    }
    let env = h.trace_core().with_state(|s| s.env().clone());
    let mut aliases: Vec<Name> = super::get_rev_aliases(env, n0.clone())
        .iter()
        .cloned()
        .collect();
    if !allow_horiz_aliases {
        let p1 = get_prefix(&n1);
        aliases.retain(|n| is_prefix_of(&get_prefix(n), &p1));
    }
    for a in aliases {
        // the macro scopes of `n₀` are not applied to aliases
        if let Some(r) = unresolve_name_core(h, n0, &mut *filter, None, a)? {
            return Ok(Some(r));
        }
    }
    unresolve_name_core(h, n0, filter, Some(&view), root_namespace_append(&n1))
}

/// `unresolveNameGlobal n₀ fullNames allowHorizAliases filter`: `unresolveNameGlobal?`'s name,
/// else `n₀`.
pub fn unresolve_name_global<'a, H: TraceM<'a>>(
    h: &mut H,
    n0: &Name,
    full_names: bool,
    allow_horiz_aliases: bool,
    filter: Filter<'_, H>,
) -> CoreResult<Name> {
    Ok(
        unresolve_name_global_q(h, n0, full_names, allow_horiz_aliases, filter)?
            .unwrap_or_else(|| n0.clone()),
    )
}

/// `unresolveNameGlobalAvoidingLocals? n₀ fullNames` with `lctx` as the `MonadLCtx`:
/// `unresolveNameGlobal?` keeping only names no local declaration takes
/// (`Option.isNone <$> resolveLocalName n`).
pub fn unresolve_name_global_avoiding_locals_q_in<'a, H: TraceM<'a>>(
    h: &mut H,
    lctx: &LocalContext,
    n0: &Name,
    full_names: bool,
) -> CoreResult<Option<Name>> {
    let mut filter =
        |h: &mut H, n: &Name| Ok(resolve_local_name_in(h, lctx, n.clone())?.get().is_none());
    unresolve_name_global_q(h, n0, full_names, false, &mut filter)
}

/// `unresolveNameGlobalAvoidingLocals n₀ fullNames` with `lctx` as the `MonadLCtx`:
/// `unresolveNameGlobalAvoidingLocals?`'s name, else `n₀`.
pub fn unresolve_name_global_avoiding_locals_in<'a, H: TraceM<'a>>(
    h: &mut H,
    lctx: &LocalContext,
    n0: &Name,
    full_names: bool,
) -> CoreResult<Name> {
    Ok(
        unresolve_name_global_avoiding_locals_q_in(h, lctx, n0, full_names)?
            .unwrap_or_else(|| n0.clone()),
    )
}

/// The local context of a monad over `MetaM` (its `MonadLCtx`).
fn lctx_of<'a, H: MetaStack<'a>>(h: &H) -> LocalContext {
    use lean_types::lean::meta::basic::ContextApi as _;
    h.meta_m().ctx().lctx().clone()
}

/// `resolveLocalName n` in a monad over `MetaM`.
pub fn resolve_local_name<'a, H: TraceM<'a> + MetaStack<'a>>(
    h: &mut H,
    n: Name,
) -> CoreResult<LOption<Prod<Expr, List<LString>>>> {
    let lctx = lctx_of(h);
    resolve_local_name_in(h, &lctx, n)
}

/// `unresolveNameGlobalAvoidingLocals? n₀ fullNames` in a monad over `MetaM`.
pub fn unresolve_name_global_avoiding_locals_q<'a, H: TraceM<'a> + MetaStack<'a>>(
    h: &mut H,
    n0: &Name,
    full_names: bool,
) -> CoreResult<Option<Name>> {
    let lctx = lctx_of(h);
    unresolve_name_global_avoiding_locals_q_in(h, &lctx, n0, full_names)
}

/// `unresolveNameGlobalAvoidingLocals n₀ fullNames` in a monad over `MetaM`.
pub fn unresolve_name_global_avoiding_locals<'a, H: TraceM<'a> + MetaStack<'a>>(
    h: &mut H,
    n0: &Name,
    full_names: bool,
) -> CoreResult<Name> {
    let lctx = lctx_of(h);
    unresolve_name_global_avoiding_locals_in(h, &lctx, n0, full_names)
}

/// `m!s` for a plain string (`MessageData.ofFormat (.text s)`).
fn text_msg(s: &str) -> MessageData {
    crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(s)),
    )
}

/// `withRef r` of a reference: `replaceRef r (← getRef)`.
fn with_ref_of<'a, H: TraceM<'a>>(h: &H, r: &Syntax) -> Syntax {
    slean_init::core_data::init::prelude::replace_ref(r, h.trace_core().ctx().r#ref())
}

/// `throwErrorAt r msg`: at `replaceRef r (← getRef)`, through `add`.
fn throw_error_at<'a, H: TraceM<'a>, T>(
    h: &mut H,
    r: &Syntax,
    msg: MessageData,
    add: AddErrorContext<'_, H>,
) -> CoreResult<T> {
    let r = with_ref_of(h, r);
    let (r, msg) = add(h, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `resolveNamespaceCore id allowEmpty` under `withRef r`: `ResolveName.resolveNamespace` over the
/// environment, the current namespace and the open declarations; "unknown namespace" when empty
/// unless `allowEmpty`.
fn resolve_namespace_core_at<'a, H: TraceM<'a>>(
    h: &mut H,
    r: &Syntax,
    id: &Name,
    allow_empty: bool,
    add: AddErrorContext<'_, H>,
) -> CoreResult<List<Name>> {
    let core = h.trace_core();
    let env = core.with_state(|s| s.env().clone());
    let cold = core.ctx().to_cold().clone();
    let nss = super::resolve_namespace(
        env,
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        id.clone(),
    );
    if !allow_empty && nss.iter().next().is_none() {
        let id =
            slean_init::core_data::init::data::to_string::name::name_to_string(id.clone(), true);
        let msg = text_msg(&format!("unknown namespace `{}`", id.as_str()));
        return throw_error_at(h, r, msg, add);
    }
    Ok(nss)
}

/// `resolveNamespace id`: the identifier's preresolved namespaces, else `resolveNamespaceCore` of
/// its name under `withRef id`; "expected identifier" for any other syntax.
pub fn resolve_namespace<'a, H: TraceM<'a>>(
    h: &mut H,
    stx: &Syntax,
    add: AddErrorContext<'_, H>,
) -> CoreResult<List<Name>> {
    match stx.view() {
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            let pre: Vec<Name> = preresolved
                .iter()
                .filter_map(|p| match p.view() {
                    PreresolvedView::Namespace { ns } => Some(ns.clone()),
                    _ => None,
                })
                .collect();
            if pre.is_empty() {
                let val = val.clone();
                resolve_namespace_core_at(h, stx, &val, false, add)
            } else {
                Ok(List::from_vec(pre))
            }
        }
        _ => throw_error_at(h, stx, text_msg("expected identifier"), add),
    }
}

/// `resolveGlobalConst stx` (`preprocessSyntaxAndResolve stx resolveGlobalConstCore`): the
/// identifier's preresolved declarations without fields, else under `withRef stx` the
/// interpretations of its name without fields (`resolveGlobalName`, then `filterFieldList`'s
/// "unknown constant" when none is left); "expected identifier" for any other syntax.
pub fn resolve_global_const<'a, H: TraceM<'a>>(
    h: &mut H,
    stx: &Syntax,
    add: AddErrorContext<'_, H>,
) -> CoreResult<List<Name>> {
    match stx.view() {
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            let pre: Vec<Name> = preresolved
                .iter()
                .filter_map(|p| match p.view() {
                    PreresolvedView::Decl { n, fields } if fields.iter().next().is_none() => {
                        Some(n.clone())
                    }
                    _ => None,
                })
                .collect();
            if !pre.is_empty() {
                return Ok(List::from_vec(pre));
            }
            let val = val.clone();
            let r = with_ref_of(h, stx);
            let cs = resolve_global_name_at(h, Some(&r), &val, true)?;
            let cs: Vec<Name> = cs
                .iter()
                .filter(|p| p.snd().iter().next().is_none())
                .map(|p| p.fst().clone())
                .collect();
            if cs.is_empty() {
                return crate::core::rt::monad_env::throw_unknown_constant_at_with(h, &r, val, add);
            }
            Ok(List::from_vec(cs))
        }
        _ => throw_error_at(h, stx, text_msg("expected identifier"), add),
    }
}

/// `ensureNonAmbiguous id cs`: the one candidate, else "ambiguous identifier" at `id` (and Lean's
/// `unreachable!` panic, returning the anonymous name, for none).
pub fn ensure_non_ambiguous<'a, H: TraceM<'a>>(
    h: &mut H,
    id: &Syntax,
    cs: &List<Name>,
    add: AddErrorContext<'_, H>,
) -> CoreResult<Name> {
    let mut it = cs.iter();
    match (it.next(), it.next()) {
        (None, _) => Ok(crate::data::panic::panic_with_pos(
            Name::anonymous(),
            "Lean.ResolveName",
            "Lean.ensureNonAmbiguous",
            429,
            11,
            "unreachable code has been reached",
        )),
        (Some(c), None) => Ok(c.clone()),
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
                    let e = crate::data::vocab::expr::mk_const(c.clone(), List::nil());
                    lean_calls::lean::expr::dbg_to_string(&e) // lean-calls: Expr.dbgToString, ported only above slean-env
                        .as_str()
                        .to_string()
                })
                .collect();
            let text = format!(
                "ambiguous identifier `{}`, possible interpretations: [{}]",
                s.as_str(),
                items.join(", ")
            );
            throw_error_at(h, id, text_msg(&text), add)
        }
    }
}

/// `resolveGlobalConstNoOverload id`: `resolveGlobalConst id`'s one candidate
/// (`ensureNonAmbiguous`).
pub fn resolve_global_const_no_overload<'a, H: TraceM<'a>>(
    h: &mut H,
    id: &Syntax,
    add: AddErrorContext<'_, H>,
) -> CoreResult<Name> {
    let cs = resolve_global_const(h, id, &mut *add)?;
    ensure_non_ambiguous(h, id, &cs, add)
}

/// `ensureReservedNameAvailable declName suffix`: "failed to declare …" (at the current reference)
/// when `declName ++ suffix` is already declared.
pub fn ensure_reserved_name_available<'a, H: TraceM<'a>>(
    h: &mut H,
    decl_name: &Name,
    suffix: &str,
    add: AddErrorContext<'_, H>,
) -> CoreResult<()> {
    let reserved = Name::str(decl_name.clone(), LString::new(suffix));
    let env = h.trace_core().with_state(|s| s.env().clone());
    if crate::env::environment::contains(env, reserved.clone(), true) {
        let msg = super::reserved::reserved_name_not_available_msg(decl_name.clone(), reserved);
        return crate::core::rt::monad_env::throw_error_with(h, msg, add);
    }
    Ok(())
}

/// `filterFieldList n cs`: the candidates without fields, else "unknown constant" at the current
/// reference.
pub fn filter_field_list<'a, H: TraceM<'a>>(
    h: &mut H,
    n: &Name,
    cs: &List<Resolution>,
    add: AddErrorContext<'_, H>,
) -> CoreResult<List<Name>> {
    let kept: Vec<Name> = cs
        .iter()
        .filter(|p| p.snd().iter().next().is_none())
        .map(|p| p.fst().clone())
        .collect();
    if kept.is_empty() {
        return crate::core::rt::monad_env::throw_unknown_constant_with(h, n.clone(), add);
    }
    Ok(List::from_vec(kept))
}

/// `ensureNoOverload n cs`: the one candidate, else "Ambiguous identifier" at the current
/// reference.
pub fn ensure_no_overload<'a, H: TraceM<'a>>(
    h: &mut H,
    n: &Name,
    cs: &List<Name>,
    add: AddErrorContext<'_, H>,
) -> CoreResult<Name> {
    let mut it = cs.iter();
    if let (Some(c), None) = (it.next(), it.next()) {
        return Ok(c.clone());
    }
    let msg = super::consts::ambiguous_identifier_msg(n.clone(), cs);
    crate::core::rt::monad_env::throw_error_with(h, msg, add)
}

/// `preprocessSyntaxAndResolve stx k`: an identifier's preresolved declarations without fields,
/// else `k` of its name under `withRef stx` (the reference `k` is given); "expected identifier"
/// for any other syntax.
pub fn preprocess_syntax_and_resolve<'a, H: TraceM<'a>>(
    h: &mut H,
    stx: &Syntax,
    k: &mut dyn FnMut(&mut H, &Syntax, Name) -> CoreResult<List<Name>>,
    add: AddErrorContext<'_, H>,
) -> CoreResult<List<Name>> {
    match stx.view() {
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            let pre: Vec<Name> = preresolved
                .iter()
                .filter_map(|p| match p.view() {
                    PreresolvedView::Decl { n, fields } if fields.iter().next().is_none() => {
                        Some(n.clone())
                    }
                    _ => None,
                })
                .collect();
            if !pre.is_empty() {
                return Ok(List::from_vec(pre));
            }
            let r = with_ref_of(h, stx);
            k(h, &r, val.clone())
        }
        _ => throw_error_at(h, stx, text_msg("expected identifier"), add),
    }
}
