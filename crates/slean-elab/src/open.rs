//! Port of Lean v4.36.0's `src/Lean/Elab/Open.lean` (Copyright (c) 2021 Microsoft Corporation,
//! Apache 2.0): `open` declarations elaborated (`OpenDecl.elabOpenDecl`) and identifiers resolved
//! uniquely in a list of namespaces (`OpenDecl.resolveNameUsingNamespaces`), over `OpenDecl.M`'s
//! local name-resolution state, so that `open A B` already sees `A` when resolving `B`.
//!
//! The Lean code is generic in its monad `m` (spec 023 DEC-1): here it is Rust over
//! [`OpenDeclM`], which the callers' monads implement (`CommandElabM`, `TermElabM`).
//! `M := StateRefT State m` is the [`State`] passed alongside, and `M`'s `MonadResolveName` reads
//! it. The generic helpers `M` calls (Lean/ResolveName.lean's resolution and its errors,
//! Lean/Linter/AmbiguousOpen.lean's lint, `activateScoped`, `addConstInfo`,
//! `throwErrorWithNestedErrors`) are written here over the same trait, as their Lean definitions
//! spell them. `withRef r x` is the effective reference `replaceRef r (← getRef)`, passed to what
//! `x` throws or logs.

use crate::info_tree::main::InfoTreeM;
use lean_obj::{LArray, LString, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::data::open_decl::OpenDecl;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::{CommandM, TermM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

type Res<T> = Result<T, Exception>;

/// The operations `elabOpenDecl`'s monads provide: `MonadEnv`, `MonadOptions`, `MonadRef`,
/// `MonadError` (`throwErrorAt`), `MonadLog` (`logWarningAt`, `getFileMap`), `MonadExcept`
/// (which exceptions `try … catch` hands to its handler), `MonadResolveName` and
/// `MonadInfoTree`.
pub trait OpenDeclM: InfoTreeM + Sized {
    fn get_env(&mut self) -> LeanEnvironment;
    /// `modifyEnv fun _ => env`.
    fn set_env(&mut self, env: LeanEnvironment);
    fn get_options(&mut self) -> Options;
    fn get_ref(&mut self) -> Syntax;
    /// The exception `throwErrorAt r msg` throws.
    fn error_at(&mut self, r: &Syntax, msg: MessageData) -> Exception;
    fn log_warning_at(&mut self, r: &Syntax, msg: MessageData) -> Res<()>;
    /// Whether the monad's `try … catch` hands `ex` to its handler.
    fn catches(&mut self, ex: &Exception) -> bool;
    fn get_file_map(&mut self) -> FileMap;
    fn get_curr_namespace(&mut self) -> Name;
    fn get_open_decls(&mut self) -> List<OpenDecl>;
}

/// `OpenDecl.State`: a local copy of name resolution state that allows us to immediately use
/// new open declarations in further name resolution, as in `open Lean Elab`.
#[derive(Clone)]
pub struct State {
    pub open_decls: List<OpenDecl>,
    pub curr_namespace: Name,
}

impl State {
    /// `{ openDecls := (← getOpenDecls), currNamespace := (← getCurrNamespace) }`.
    fn of<M: OpenDeclM>(m: &mut M) -> State {
        State {
            open_decls: m.get_open_decls(),
            curr_namespace: m.get_curr_namespace(),
        }
    }
}

fn text(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

fn compose(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| text(""));
    it.fold(first, MessageData::compose)
}

fn name_to_string(n: &Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
        .as_str()
        .to_string()
}

fn is_nil<T: Value>(l: &List<T>) -> bool {
    l.iter().next().is_none()
}

fn throw_error_at<M: OpenDeclM, T>(m: &mut M, r: &Syntax, msg: MessageData) -> Res<T> {
    Err(m.error_at(r, msg))
}

/// `throwError msg` at the current reference.
fn throw_error<M: OpenDeclM, T>(m: &mut M, msg: MessageData) -> Res<T> {
    let r = m.get_ref();
    throw_error_at(m, &r, msg)
}

/// The reference under `withRef stx`: `replaceRef stx (← getRef)`.
fn eff_ref<M: OpenDeclM>(m: &mut M, stx: &Syntax) -> Syntax {
    let r = m.get_ref();
    lean_calls::init::prelude::replace_ref(stx, &r)
}

/// `mkConst n`.
fn mk_const(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

// ---------------------------------------------------------------------------------------------
// Lean/Exception.lean: unknown constants

/// `mkUnknownIdentifierMessageCore msg declHint`: a note when `declHint` exists but is not
/// accessible here (private, or imported privately).
fn mk_unknown_identifier_message_core<M: OpenDeclM>(
    m: &mut M,
    msg: MessageData,
    decl_hint: &Name,
) -> MessageData {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.get_env();
    if matches!(
        decl_hint.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) || !env.is_exporting()
    {
        return msg;
    }
    let private_env = lean_calls::lean::environment::set_exporting(env.clone(), false);
    if !lean_calls::lean::environment::contains(private_env.clone(), decl_hint.clone(), true) {
        return msg;
    }
    let c = MessageData::with_context(
        lean_types::lean::message::MessageDataContext::mk(
            private_env,
            slean_core::rt::imports::metavar_context_default(),
            lean_calls::lean::local_context::EMPTY.get().clone(),
            lean_calls::lean::data::options::EMPTY.get().clone(),
        ),
        lean_calls::lean::message::of_const_name(decl_hint.clone(), false),
    );
    let note = match lean_calls::lean::environment::get_module_idx_for_q(&env, decl_hint).get() {
        None => compose(vec![
            text("A private declaration `"),
            c,
            text("` (from the current module) exists but would need to be public to access here."),
        ]),
        Some(idx) => {
            let header = lean_calls::lean::environment::header(&env);
            let i = idx.to_u64().unwrap_or(u64::MAX) as usize;
            let module = header
                .module_names()
                .iter()
                .nth(i)
                .cloned()
                .unwrap_or_else(Name::anonymous);
            if lean_calls::lean::private_name::is_private_name(decl_hint) {
                compose(vec![
                    text("A private declaration `"),
                    c,
                    text("` (from `"),
                    lean_calls::lean::message::of_name(module),
                    text("`) exists but would need to be public to access here."),
                ])
            } else {
                compose(vec![
                    text("A public declaration `"),
                    c,
                    text("` exists but is imported privately; consider adding `public import "),
                    lean_calls::lean::message::of_name(module),
                    text("`."),
                ])
            }
        }
    };
    MessageData::compose(msg, lean_calls::lean::message::note(note))
}

/// `throwUnknownConstantAt ref constName`.
fn throw_unknown_constant_at<M: OpenDeclM, T>(m: &mut M, r: &Syntax, const_name: &Name) -> Res<T> {
    let msg = compose(vec![
        text("Unknown constant `"),
        lean_calls::lean::message::of_const_name(const_name.clone(), false),
        text("`"),
    ]);
    // `throwUnknownIdentifierAt (declHint := constName)`: `mkUnknownIdentifierMessage`'s tag.
    let msg = mk_unknown_identifier_message_core(m, msg, const_name);
    let msg = MessageData::tagged(
        lean_calls::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
            .get()
            .clone(),
        msg,
    );
    throw_error_at(m, r, msg)
}

// ---------------------------------------------------------------------------------------------
// Lean/ResolveName.lean at `M`

/// `checkPrivateInPublic id` (its warning at `r`).
fn check_private_in_public<M: OpenDeclM>(m: &mut M, r: &Syntax, id: &Name) -> Res<()> {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let env = m.get_env();
    if !env.is_exporting() || !lean_calls::lean::private_name::is_private_name(id) {
        return Ok(());
    }
    let opts = m.get_options();
    let warn = lean_calls::lean::resolve_name::WARN.get();
    if !lean_calls::lean::data::options::options_get_bool(
        &opts,
        warn.name(),
        warn.def_value().get(),
    ) {
        return Ok(());
    }
    let msg = compose(vec![
        text("Private declaration `"),
        lean_calls::lean::message::of_const_name(id.clone(), false),
        text(
            "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning.",
        ),
    ]);
    m.log_warning_at(r, msg)
}

/// `resolveGlobalName id` at `M` (with logging, at `r`).
fn resolve_global_name<M: OpenDeclM>(
    m: &mut M,
    st: &State,
    r: &Syntax,
    id: &Name,
) -> Res<Vec<(Name, List<LString>)>> {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let env = m.get_env();
    let opts = m.get_options();
    let res = lean_calls::lean::resolve_name::resolve_name_resolve_global_name(
        env.clone(),
        &opts,
        st.curr_namespace.clone(),
        st.open_decls.clone(),
        id.clone(),
    );
    let res: Vec<(Name, List<LString>)> = res
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect();
    if env.is_exporting()
        && let Some(prv) = res
            .iter()
            .find(|(n, _)| lean_calls::lean::private_name::is_private_name(n))
    {
        let prv = prv.0.clone();
        check_private_in_public(m, r, &prv)?;
    }
    Ok(res)
}

/// `resolveGlobalConstNoOverloadCore n` at `M` (its errors at `r`): `filterFieldList` (an unknown
/// constant when no candidate is a constant), then `ensureNoOverload`.
fn resolve_global_const_no_overload_core<M: OpenDeclM>(
    m: &mut M,
    st: &State,
    r: &Syntax,
    n: &Name,
) -> Res<Name> {
    let cs = resolve_global_name(m, st, r, n)?;
    let cs: Vec<Name> = cs
        .into_iter()
        .filter(|(_, fields)| is_nil(fields))
        .map(|(c, _)| c)
        .collect();
    if cs.is_empty() {
        return throw_unknown_constant_at(m, r, n);
    }
    if cs.len() == 1 {
        return Ok(cs[0].clone());
    }
    let consts: Vec<MessageData> = cs
        .iter()
        .map(|c| lean_calls::lean::message::of_expr(mk_const(c)))
        .collect();
    let msg = compose(vec![
        text("Ambiguous identifier `"),
        lean_calls::lean::message::of_name(n.clone()),
        text("`; possible interpretations: "),
        lean_calls::lean::message::of_list(List::from_vec(consts)),
    ]);
    throw_error_at(m, r, msg)
}

/// `resolveNamespaceCore id` at `M` (its error at `r`).
fn resolve_namespace_core<M: OpenDeclM>(
    m: &mut M,
    st: &State,
    r: &Syntax,
    id: &Name,
) -> Res<List<Name>> {
    let env = m.get_env();
    let nss = lean_calls::lean::resolve_name::resolve_name_resolve_namespace(
        env,
        st.curr_namespace.clone(),
        st.open_decls.clone(),
        id.clone(),
    );
    if is_nil(&nss) {
        let msg = text(&format!("unknown namespace `{}`", name_to_string(id)));
        return throw_error_at(m, r, msg);
    }
    Ok(nss)
}

/// `resolveNamespace id` at `M`: the identifier's preresolved namespaces, else
/// `resolveNamespaceCore` at the identifier.
fn resolve_namespace<M: OpenDeclM>(m: &mut M, st: &State, stx: &Syntax) -> Res<List<Name>> {
    use lean_types::init::prelude::PreresolvedView;
    let SyntaxView::Ident {
        val, preresolved, ..
    } = stx.view()
    else {
        return throw_error_at(m, stx, text("expected identifier"));
    };
    let pre: Vec<Name> = preresolved
        .iter()
        .filter_map(|p| match p.view() {
            PreresolvedView::Namespace { ns } => Some(ns.clone()),
            _ => None,
        })
        .collect();
    if !pre.is_empty() {
        return Ok(List::from_vec(pre));
    }
    let val = val.clone();
    let r = eff_ref(m, stx);
    resolve_namespace_core(m, st, &r, &val)
}

/// `resolveUniqueNamespace id` at `M`.
fn resolve_unique_namespace<M: OpenDeclM>(m: &mut M, st: &State, stx: &Syntax) -> Res<Name> {
    let nss = resolve_namespace(m, st, stx)?;
    let nss: Vec<Name> = nss.iter().cloned().collect();
    if nss.len() == 1 {
        return Ok(nss[0].clone());
    }
    let shown: Vec<String> = nss.iter().map(name_to_string).collect();
    let msg = text(&format!(
        "ambiguous namespace `{}`, possible interpretations: `[{}]`",
        name_to_string(&lean_calls::init::prelude::get_id(stx)),
        shown.join(", ")
    ));
    throw_error(m, msg)
}

// ---------------------------------------------------------------------------------------------
// Lean/Linter/AmbiguousOpen.lean at `M`

mod ambiguous_open {
    lean_obj::global! {
        /// `Lean.Linter.linter.ambiguousOpen`.
        pub static LINTER_AMBIGUOUS_OPEN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_ambiguousOpen";
    }
}

/// `rootNamespace`: `_root_`.
fn root_namespace() -> Name {
    Name::str(Name::anonymous(), LString::new("_root_"))
}

/// `scopeCandidates env id ns` (private): every `p ++ id` that is a namespace for a prefix `p`
/// of `ns`, innermost first, ending with the root namespace's.
fn scope_candidates(env: &LeanEnvironment, id: &Name, ns: &Name) -> Vec<Name> {
    use lean_types::init::prelude::NameView;
    match ns.view() {
        NameView::Str { pre, .. } => {
            let mut rest = scope_candidates(env, id, pre);
            let full = lean_calls::init::prelude::name_append(ns.clone(), id.clone());
            if lean_calls::lean::namespace::is_namespace(env.clone(), &full) {
                rest.insert(0, full);
            }
            rest
        }
        _ => {
            let id = lean_calls::init::meta::defs::replace_prefix(
                id.clone(),
                &root_namespace(),
                &Name::anonymous(),
            );
            if lean_calls::lean::namespace::is_namespace(env.clone(), &id) {
                vec![id]
            } else {
                Vec::new()
            }
        }
    }
}

/// `getLinterOptions`: the options with the environment's merged linter sets
/// (`Options.toLinterOptions`).
fn get_linter_options<M: OpenDeclM>(m: &mut M) -> lean_types::lean::linter::init::LinterOptions {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::linter::init::{LinterOptions, LinterSetsStateApi as _};
    let env = m.get_env();
    let opts = m.get_options();
    let ext = lean_calls::lean::linter::init::LINTER_SETS_EXT.get();
    let async_mode = ext.to_env_extension().async_mode().clone();
    let state = lean_calls::lean::environment::get_state(
        lean_calls::lean::linter::init::INST_INHABITED_LINTER_SETS_STATE
            .get()
            .clone(),
        ext,
        env,
        &async_mode,
        Name::anonymous(),
        false,
    );
    LinterOptions::mk(opts, Value::from_obj(state.merged().clone()))
}

/// `logLint linterOption stx msg`.
fn log_lint<M: OpenDeclM>(
    m: &mut M,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: &Syntax,
    msg: MessageData,
) -> Res<()> {
    let disable = lean_calls::lean::message::note(compose(vec![
        text("This linter can be disabled with `set_option "),
        lean_calls::lean::message::of_name(opt.name().clone()),
        text(" false`"),
    ]));
    let msg = MessageData::of_originating_syntax(
        stx.clone(),
        MessageData::tagged(
            opt.name().clone(),
            MessageData::tagged(
                lean_calls::lean::linter::init::LINTER_MESSAGE_TAG
                    .get()
                    .clone(),
                MessageData::compose(msg, disable),
            ),
        ),
    );
    m.log_warning_at(stx, msg)
}

/// `Linter.checkAmbiguousOpen nsStx resolved` at `M`: a warning when the namespace identifier
/// of an `open` can also be read as an existing namespace this `open` silently does not open.
fn check_ambiguous_open<M: OpenDeclM>(
    m: &mut M,
    st: &State,
    ns_stx: &Syntax,
    resolved: &List<Name>,
) -> Res<()> {
    use lean_types::init::prelude::{PreresolvedView, SourceInfoView};
    use lean_types::lean::data::open_decl::OpenDeclView;
    let opt = ambiguous_open::LINTER_AMBIGUOUS_OPEN.get();
    let lo = get_linter_options(m);
    if !lean_calls::lean::linter::init::get_linter_value(opt, &lo) {
        return Ok(());
    }
    let SyntaxView::Ident {
        info,
        val: id,
        preresolved,
        ..
    } = ns_stx.view()
    else {
        return Ok(());
    };
    // Macro-generated `open` declarations cannot be fixed at the use site.
    if !matches!(info.view(), SourceInfoView::Original { .. }) {
        return Ok(());
    }
    // Identifiers with preresolved namespaces are not resolved against the environment.
    if preresolved
        .iter()
        .any(|p| matches!(p.view(), PreresolvedView::Namespace { .. }))
    {
        return Ok(());
    }
    // `resolved.eraseDups`
    let mut uniq: Vec<Name> = Vec::new();
    for n in resolved.iter() {
        if !uniq.contains(n) {
            uniq.push(n.clone());
        }
    }
    let resolved = uniq;
    let env = m.get_env();
    let curr = st.curr_namespace.clone();
    let candidates = scope_candidates(&env, id, &curr);
    let is_accessible = |n: &Name| {
        lean_calls::lean::data::name::is_prefix_of(n, &curr)
            || st.open_decls.iter().any(|d| match d.view() {
                OpenDeclView::Simple { ns, except } => is_nil(except) && ns == n,
                _ => false,
            })
    };
    let shadowed: Vec<Name> = candidates
        .into_iter()
        .filter(|n| !resolved.contains(n) && !is_accessible(n))
        .collect();
    if shadowed.is_empty() {
        return Ok(());
    }
    let display = |n: &Name| {
        compose(vec![
            text("`"),
            lean_calls::lean::message::of_name(lean_calls::init::prelude::name_append(
                root_namespace(),
                n.clone(),
            )),
            text("`"),
        ])
    };
    let display_all = |ns: &[Name]| {
        lean_calls::lean::message::join_sep(
            List::from_vec(ns.iter().map(display).collect()),
            text(", "),
        )
    };
    let shadowed_note = if shadowed.len() == 1 {
        compose(vec![
            display_all(&shadowed),
            text(" is silently not opened"),
        ])
    } else {
        compose(vec![
            display_all(&shadowed),
            text(" are silently not opened"),
        ])
    };
    let head = resolved.first().cloned().unwrap_or_else(Name::anonymous);
    let hint = compose(vec![
        text(" Specify the namespace unambiguously, e.g. `"),
        lean_calls::lean::message::of_name(lean_calls::init::prelude::name_append(
            root_namespace(),
            head,
        )),
        text(
            "`. The warning can sometimes also be addressed by moving the `open` outside of the surrounding `namespace`.",
        ),
    ]);
    let msg = if resolved.len() == 1 {
        compose(vec![
            text("Ambiguous namespace `"),
            lean_calls::lean::message::of_name(id.clone()),
            text("`: it is interpreted as "),
            display(&resolved[0]),
            text(" because this `open` occurs inside `namespace "),
            lean_calls::lean::message::of_name(curr.clone()),
            text("`, while "),
            shadowed_note,
            text("."),
        ])
    } else {
        compose(vec![
            text("Ambiguous namespace `"),
            lean_calls::lean::message::of_name(id.clone()),
            text("`: this `open` refers to all of "),
            display_all(&resolved),
            text(", while "),
            shadowed_note,
            text(" because the `open` occurs inside `namespace "),
            lean_calls::lean::message::of_name(curr.clone()),
            text("`."),
        ])
    };
    let msg = MessageData::compose(msg, hint);
    log_lint(m, opt, ns_stx, msg)
}

// ---------------------------------------------------------------------------------------------
// `activateScoped`, `addConstInfo`, `throwErrorWithNestedErrors` at `M`

/// `activateScoped namespaceName`: every scoped environment extension's entries of the namespace
/// activated.
fn activate_scoped<M: OpenDeclM>(m: &mut M, ns: &Name) -> Res<()> {
    let exts = lean_obj::monad::LeanRef::<LArray<lean_obj::Obj>>::new(
        lean_calls::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("scopedEnvExtensionsRef is an IO.Ref")
    .get();
    for ext in exts.iter() {
        let env = m.get_env();
        let env = lean_calls::lean::scoped_env_extension::scoped_env_extension_activate_scoped::<
            lean_obj::Obj,
            lean_obj::Obj,
            lean_obj::Obj,
        >(Value::from_obj(ext.clone()), env, ns.clone());
        m.set_env(env);
    }
    Ok(())
}

/// `addConstInfo stx n`: the constant `n` (at its own universe parameters, `getConstVal`) as a
/// term info leaf for `stx`.
fn add_const_info<M: OpenDeclM>(m: &mut M, stx: &Syntax, n: &Name) -> Res<()> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::elab::info_tree::types::{ElabInfo, Info, TermInfo};
    let env = m.get_env();
    let val = lean_calls::lean::environment::find_const_val_q(env, n.clone(), false);
    let Some(val) = val.get().cloned() else {
        let r = m.get_ref();
        return throw_unknown_constant_at(m, &r, n);
    };
    let levels: Vec<lean_types::lean::level::Level> = val
        .level_params()
        .iter()
        .map(|p| lean_types::lean::level::Level::param(p.clone()))
        .collect();
    let expr = Expr::r#const(n.clone(), List::from_vec(levels));
    let info = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx.clone()),
        lean_calls::lean::local_context::EMPTY.get().clone(),
        LOption::none(),
        expr,
        false,
        false,
    );
    crate::info_tree::main::push_info_leaf(m, Info::of_term_info(info));
    Ok(())
}

/// `nestedExceptionToMessageData ex` with `r` as the reference: the exception's message,
/// prefixed with its position when it is not the reference's.
fn nested_exception_to_message_data<M: OpenDeclM>(
    m: &mut M,
    r: &Syntax,
    ex: &Exception,
) -> MessageData {
    let pos = lean_calls::init::prelude::syntax_get_pos_q(r, false)
        .get()
        .map(|p| p.byte_idx().clone())
        .unwrap_or_else(|| lean_obj::Nat::small(0));
    let ex_ref = lean_calls::lean::exception::get_ref(ex);
    let msg = lean_calls::lean::exception::to_message_data(ex.clone());
    match lean_calls::init::prelude::syntax_get_pos_q(&ex_ref, false).get() {
        None => msg,
        Some(ex_pos) if *ex_pos.byte_idx() == pos => msg,
        Some(ex_pos) => {
            let fm = m.get_file_map();
            let p = lean_calls::lean::data::position::to_position(fm, ex_pos);
            compose(vec![text(&format!("{}:{} ", p.line(), p.column())), msg])
        }
    }
}

/// `throwErrorWithNestedErrors msg exs` (at `r`).
fn throw_error_with_nested_errors<M: OpenDeclM, T>(
    m: &mut M,
    r: &Syntax,
    msg: MessageData,
    exs: &[Exception],
) -> Res<T> {
    let nested: Vec<MessageData> = exs
        .iter()
        .map(|ex| nested_exception_to_message_data(m, r, ex))
        .collect();
    let msg = compose(vec![
        msg,
        text(", errors "),
        lean_calls::lean::message::to_message_list(LArray::from_vec(nested)),
    ]);
    throw_error_at(m, r, msg)
}

// ---------------------------------------------------------------------------------------------
// Lean/Elab/Open.lean

/// `OpenDecl.resolveId ns idStx`: `ns ++ id` when it is a constant, else the unique global
/// constant it resolves to (at `idStx`).
pub fn resolve_id<M: OpenDeclM>(m: &mut M, st: &State, ns: &Name, id_stx: &Syntax) -> Res<Name> {
    let decl_name = lean_calls::init::prelude::name_append(
        ns.clone(),
        lean_calls::init::prelude::get_id(id_stx),
    );
    if lean_calls::lean::environment::contains(m.get_env(), decl_name.clone(), true) {
        return Ok(decl_name);
    }
    let r = eff_ref(m, id_stx);
    resolve_global_const_no_overload_core(m, st, &r, &decl_name)
}

/// `addOpenDecl decl` (private).
fn add_open_decl(st: &mut State, decl: OpenDecl) {
    st.open_decls = List::cons(decl, st.open_decls.clone());
}

/// `OpenDecl.resolveNameUsingNamespacesCore nss idStx`: the identifier resolved in exactly one
/// of the namespaces; else the failures (`failed to open`) or the ambiguity reported.
pub fn resolve_name_using_namespaces_core<M: OpenDeclM>(
    m: &mut M,
    st: &State,
    nss: &List<Name>,
    id_stx: &Syntax,
) -> Res<Name> {
    let mut exs: Vec<Exception> = Vec::new();
    let mut result: Vec<Name> = Vec::new();
    for ns in nss.iter() {
        match resolve_id(m, st, ns, id_stx) {
            Ok(decl_name) => result.push(decl_name),
            Err(ex) if m.catches(&ex) => exs.push(ex),
            Err(ex) => return Err(ex),
        }
    }
    let r = eff_ref(m, id_stx);
    if exs.len() == nss.len() {
        if exs.len() == 1 {
            return Err(exs.remove(0));
        }
        return throw_error_with_nested_errors(m, &r, text("failed to open"), &exs);
    }
    if result.len() == 1 {
        return Ok(result.remove(0));
    }
    let consts: Vec<MessageData> = result
        .iter()
        .map(|c| lean_calls::lean::message::of_expr(mk_const(c)))
        .collect();
    let msg = compose(vec![
        text("ambiguous identifier `"),
        lean_calls::lean::message::of_name(lean_calls::init::prelude::get_id(id_stx)),
        text("`, possible interpretations: "),
        lean_calls::lean::message::of_array(LArray::from_vec(consts)),
    ]);
    throw_error_at(m, &r, msg)
}

fn kind(k: &str) -> Name {
    ["Lean", "Parser", "Command", k]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

fn args(stx: &Syntax) -> Vec<Syntax> {
    crate::quot::args(stx)
}

/// `OpenDecl.elabOpenDecl stx`: the open declarations after `stx` (`open A B`, `open scoped A`,
/// `open A (x y)`, `open A hiding x`, `open A renaming x → y`), its scoped extensions activated
/// and its constants recorded in the info tree.
pub fn elab_open_decl<M: OpenDeclM>(m: &mut M, stx: &Syntax) -> Res<List<OpenDecl>> {
    let mut st = State::of(m);
    let is = |k: &str| lean_calls::init::prelude::is_of_kind(stx.clone(), &kind(k));
    let a = args(stx);
    if is("openSimple") && a.len() == 1 {
        for ns in args(&a[0]) {
            let resolved = resolve_namespace(m, &st, &ns)?;
            check_ambiguous_open(m, &st, &ns, &resolved)?;
            for ns in resolved.iter() {
                add_open_decl(&mut st, OpenDecl::simple(ns.clone(), List::nil()));
                activate_scoped(m, ns)?;
            }
        }
    } else if is("openScoped") && a.len() == 2 {
        for ns in args(&a[1]) {
            let resolved = resolve_namespace(m, &st, &ns)?;
            check_ambiguous_open(m, &st, &ns, &resolved)?;
            for ns in resolved.iter() {
                activate_scoped(m, ns)?;
            }
        }
    } else if is("openOnly") && a.len() == 4 {
        let ns = &a[0];
        let nss = resolve_namespace(m, &st, ns)?;
        check_ambiguous_open(m, &st, ns, &nss)?;
        for id_stx in args(&a[2]) {
            let decl_name = resolve_name_using_namespaces_core(m, &st, &nss, &id_stx)?;
            if m.get_info_state().enabled() {
                add_const_info(m, &id_stx, &decl_name)?;
            }
            let id = lean_calls::init::prelude::get_id(&id_stx);
            add_open_decl(&mut st, OpenDecl::explicit(id, decl_name));
        }
    } else if is("openHiding") && a.len() == 3 {
        let ns_stx = &a[0];
        let ns = resolve_unique_namespace(m, &st, ns_stx)?;
        check_ambiguous_open(m, &st, ns_stx, &List::from_vec(vec![ns.clone()]))?;
        activate_scoped(m, &ns)?;
        let ids = args(&a[2]);
        for id in &ids {
            let decl_name = resolve_id(m, &st, &ns, id)?;
            if m.get_info_state().enabled() {
                add_const_info(m, id, &decl_name)?;
            }
        }
        let ids: Vec<Name> = ids.iter().map(lean_calls::init::prelude::get_id).collect();
        add_open_decl(&mut st, OpenDecl::simple(ns, List::from_vec(ids)));
    } else if is("openRenaming") && a.len() == 3 {
        let ns_stx = &a[0];
        let ns = resolve_unique_namespace(m, &st, ns_stx)?;
        check_ambiguous_open(m, &st, ns_stx, &List::from_vec(vec![ns.clone()]))?;
        // `$[$froms -> $tos],*`: the items, every other argument of the separated list.
        let items: Vec<Syntax> = args(&a[2]).into_iter().step_by(2).collect();
        for item in items {
            let it = args(&item);
            if it.len() != 3 {
                return Err(crate::exception::unsupported_syntax_exception());
            }
            let (from, to) = (&it[0], &it[2]);
            let decl_name = resolve_id(m, &st, &ns, from)?;
            if m.get_info_state().enabled() {
                add_const_info(m, from, &decl_name)?;
                add_const_info(m, to, &decl_name)?;
            }
            add_open_decl(
                &mut st,
                OpenDecl::explicit(lean_calls::init::prelude::get_id(to), decl_name),
            );
        }
    } else {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    Ok(st.open_decls)
}

/// `OpenDecl.resolveNameUsingNamespaces nss idStx`: `resolveNameUsingNamespacesCore` under the
/// monad's own name resolution state.
pub fn resolve_name_using_namespaces<M: OpenDeclM>(
    m: &mut M,
    nss: &List<Name>,
    id_stx: &Syntax,
) -> Res<Name> {
    let st = State::of(m);
    resolve_name_using_namespaces_core(m, &st, nss, id_stx)
}

// ---------------------------------------------------------------------------------------------
// The callers' monads

impl OpenDeclM for CommandM<'_> {
    fn get_env(&mut self) -> LeanEnvironment {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn set_env(&mut self, env: LeanEnvironment) {
        use lean_types::lean::elab::command::StateApi as _;
        self.state().update(|s| s.with_env(env));
    }
    fn get_options(&mut self) -> Options {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::command::get_scope(self)
            .map(|s| s.opts().clone())
            .unwrap_or_else(|_| lean_calls::lean::data::options::EMPTY.get().clone())
    }
    fn get_ref(&mut self) -> Syntax {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().r#ref().clone()
    }
    fn error_at(&mut self, r: &Syntax, msg: MessageData) -> Exception {
        match lean_calls::lean::elab::mutual_def::throw_error_at_command_elab_mutual_def(
            self, r, msg,
        ) {
            Err(e) => e,
            Ok(_) => unreachable!("throwErrorAt returned"),
        }
    }
    fn log_warning_at(&mut self, r: &Syntax, msg: MessageData) -> Res<()> {
        lean_calls::lean::elab::declaration::log_warning_at_elab_declaration(self, r, msg).map(drop)
    }
    fn catches(&mut self, ex: &Exception) -> bool {
        // `Command.tryCatch`: interrupts are not caught.
        !lean_calls::lean::exception::is_interrupt(ex)
    }
    fn get_file_map(&mut self) -> FileMap {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().file_map().clone()
    }
    fn get_curr_namespace(&mut self) -> Name {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::command::get_scope(self)
            .map(|s| s.curr_namespace().clone())
            .unwrap_or_else(|_| Name::anonymous())
    }
    fn get_open_decls(&mut self) -> List<OpenDecl> {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::command::get_scope(self)
            .map(|s| s.open_decls().clone())
            .unwrap_or_else(|_| List::nil())
    }
}

impl OpenDeclM for TermM<'_> {
    fn get_env(&mut self) -> LeanEnvironment {
        use slean_core::rt::core_m::CoreOps as _;
        self.inner_mut().inner_mut().env()
    }
    fn set_env(&mut self, env: LeanEnvironment) {
        // `TermElabM`'s `modifyEnv` is `MetaM`'s: Core's and Meta's caches reset.
        slean_meta::imports::meta_modify_env(self.inner_mut(), |_| env);
    }
    fn get_options(&mut self) -> Options {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.inner().inner().ctx().to_cold().options().clone()
    }
    fn get_ref(&mut self) -> Syntax {
        use lean_types::lean::core_m::ContextApi as _;
        self.inner().inner().ctx().r#ref().clone()
    }
    fn error_at(&mut self, r: &Syntax, msg: MessageData) -> Exception {
        match lean_calls::lean::elab::declaration::throw_error_at_elab_axiom(self, r, msg) {
            Err(e) => e,
            Ok(_) => unreachable!("throwErrorAt returned"),
        }
    }
    fn log_warning_at(&mut self, r: &Syntax, msg: MessageData) -> Res<()> {
        lean_calls::lean::elab::tactic::vc_gen::frontend::log_warning_at_term(self, r, msg)
            .map(drop)
    }
    fn catches(&mut self, ex: &Exception) -> bool {
        // `Core.tryCatch`: interrupts and runtime exceptions are not caught.
        !lean_calls::lean::exception::is_interrupt(ex)
            && !lean_calls::lean::core_m::is_runtime(ex.clone())
    }
    fn get_file_map(&mut self) -> FileMap {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.inner().inner().ctx().to_cold().file_map().clone()
    }
    fn get_curr_namespace(&mut self) -> Name {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.inner()
            .inner()
            .ctx()
            .to_cold()
            .curr_namespace()
            .clone()
    }
    fn get_open_decls(&mut self) -> List<OpenDecl> {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.inner().inner().ctx().to_cold().open_decls().clone()
    }
}
