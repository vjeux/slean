//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinCommand.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): scope management (`addScope`, `addScopes`, `addNamespace`, `popScopes`,
//! `withNamespace`), the scope-name helpers, and the `namespace`/`universe` elaborators. The other
//! command elaborators stay compiled for now.

use crate::command::{get_scope, run};
use crate::options::name_of;
use lean_calls::init::prelude::get_arg;
use lean_obj::{LString, LeanLazy, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, TSyntax};
use lean_types::lean::elab::command::StateApi;
use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type CommandResult<T> = Result<T, Exception>;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

static NAMESPACE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "namespace"]));

fn throw<T>(m: &mut CommandM<'_>, s: &str) -> CommandResult<T> {
    let msg = lean_calls::lean::message::string_to_message_data(LString::new(s));
    lean_calls::lean::elab::command::command_throw_error(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

/// `addScope isNewNamespace header newNamespace isNoncomputable isPublic isMeta attrs`: a new scope
/// inheriting the innermost one's flags and attributes, with the namespace registered (and its
/// scoped entries activated when it is new).
#[allow(clippy::too_many_arguments)]
pub fn add_scope(
    m: &mut CommandM<'_>,
    is_new_namespace: bool,
    header: LString,
    new_namespace: Name,
    is_noncomputable: bool,
    is_public: bool,
    is_meta: bool,
    attrs: List<TSyntax>,
) -> CommandResult<()> {
    let ns = new_namespace.clone();
    m.state().update(move |s| {
        let env = lean_calls::lean::namespace::register_namespace(s.env().clone(), ns.clone());
        let head = s
            .scopes()
            .iter()
            .next()
            .cloned()
            .expect("the scope stack is never empty");
        let mut all_attrs: Vec<TSyntax> = head.attrs().iter().cloned().collect();
        all_attrs.extend(attrs.iter().cloned());
        let scope = head
            .clone()
            .with_header(header)
            .with_curr_namespace(ns)
            .with_is_noncomputable(head.is_noncomputable() || is_noncomputable)
            .with_is_public(head.is_public() || is_public)
            .with_is_meta(head.is_meta() || is_meta)
            .with_attrs(List::from_vec(all_attrs));
        let scopes = List::cons(scope, s.scopes().clone());
        s.with_env(env).with_scopes(scopes)
    });
    lean_calls::lean::elab::builtin_command::push_scope_at_add_scope(m)?;
    if is_new_namespace {
        lean_calls::lean::elab::builtin_command::activate_scoped_at_add_scope(m, new_namespace)?;
    }
    Ok(())
}

/// `addScopes.go`: one scope per component of `header`, outermost first.
#[allow(clippy::too_many_arguments)]
pub fn add_scopes_go(
    m: &mut CommandM<'_>,
    is_new_namespace: bool,
    is_noncomputable: bool,
    is_public: bool,
    is_meta: bool,
    attrs: List<TSyntax>,
    header: Name,
) -> CommandResult<()> {
    match header.view() {
        NameView::Anonymous => Ok(()),
        NameView::Str { pre, str } => {
            let (pre, h) = (pre.clone(), str.clone());
            add_scopes_go(
                m,
                is_new_namespace,
                is_noncomputable,
                is_public,
                is_meta,
                attrs.clone(),
                pre,
            )?;
            let curr_namespace = get_scope(m)?.curr_namespace().clone();
            let ns = if is_new_namespace {
                Name::str(curr_namespace, h.clone())
            } else {
                curr_namespace
            };
            add_scope(
                m,
                is_new_namespace,
                h,
                ns,
                is_noncomputable,
                is_public,
                is_meta,
                attrs,
            )
        }
        NameView::Num { .. } => throw(m, "invalid scope"),
    }
}

/// `addScopes header isNewNamespace isNoncomputable isPublic isMeta attrs`.
pub fn add_scopes(
    m: &mut CommandM<'_>,
    header: Name,
    is_new_namespace: bool,
    is_noncomputable: bool,
    is_public: bool,
    is_meta: bool,
    attrs: List<TSyntax>,
) -> CommandResult<()> {
    add_scopes_go(
        m,
        is_new_namespace,
        is_noncomputable,
        is_public,
        is_meta,
        attrs,
        header,
    )
}

/// `addNamespace header`: the scopes of `namespace header`.
pub fn add_namespace(m: &mut CommandM<'_>, header: Name) -> CommandResult<()> {
    add_scopes(m, header, true, false, false, false, List::nil())
}

/// `popScopes numScopes`: `popScope`, `numScopes` times.
pub fn pop_scopes(m: &mut CommandM<'_>, num_scopes: &Nat) -> CommandResult<()> {
    // A count past `u64` never finishes in Lean either.
    let n = num_scopes.to_u64().unwrap_or(u64::MAX);
    for _ in 0..n {
        lean_calls::lean::elab::builtin_command::pop_scope_at_pop_scopes(m)?;
    }
    Ok(())
}

/// `withNamespace ns elabFn`: `elabFn` inside `namespace ns`.
pub fn with_namespace(m: &mut CommandM<'_>, ns: Name, elab_fn: Obj) -> CommandResult<Obj> {
    add_namespace(m, ns.clone())?;
    let a = run(m, &elab_fn)?;
    let n = lean_calls::lean::data::name::get_num_parts(&ns);
    let k = n
        .to_u64()
        .and_then(|k| usize::try_from(k).ok())
        .unwrap_or(usize::MAX);
    m.state().update(move |s| {
        let rest: Vec<Scope> = s.scopes().iter().skip(k).cloned().collect();
        s.with_scopes(List::from_vec(rest))
    });
    pop_scopes(m, &n)?;
    Ok(a)
}

/// `innermostScopeName? scopes`: the innermost scope's name (none for an anonymous section).
pub fn innermost_scope_name_q(scopes: List<Scope>) -> LOption<Name> {
    match scopes.iter().next() {
        Some(s) if s.header().as_str().is_empty() => LOption::none(),
        Some(s) => LOption::some(Name::str(Name::anonymous(), s.header().clone())),
        None => LOption::some(Name::anonymous()),
    }
}

/// `checkEndHeader name scopes`: none when `end name` closes the innermost scopes, otherwise the
/// name it should have used.
pub fn check_end_header(name: Name, scopes: List<Scope>) -> LOption<Name> {
    let ss: Vec<Scope> = scopes.iter().cloned().collect();
    check_end_header_aux(&name, &ss)
}

fn check_end_header_aux(name: &Name, scopes: &[Scope]) -> LOption<Name> {
    match (name.view(), scopes.split_first()) {
        (NameView::Anonymous, _) => LOption::none(),
        (NameView::Str { pre, str: s }, Some((scope, rest))) => {
            let h = scope.header();
            if h.as_str() == s.as_str() {
                match check_end_header_aux(pre, rest).get() {
                    Some(n) => LOption::some(Name::str(n.clone(), s.clone())),
                    None => LOption::none(),
                }
            } else {
                LOption::some(Name::str(Name::anonymous(), h.clone()))
            }
        }
        _ => LOption::some(Name::anonymous()),
    }
}

/// `nameOfScopes ss n`: the names of the innermost `n` scopes, up to an anonymous one.
pub fn name_of_scopes(ss: List<Scope>, n: &Nat) -> Name {
    let v: Vec<Scope> = ss.iter().cloned().collect();
    let k = n
        .to_u64()
        .and_then(|k| usize::try_from(k).ok())
        .unwrap_or(usize::MAX);
    name_of_scopes_aux(&v, k)
}

fn name_of_scopes_aux(ss: &[Scope], n: usize) -> Name {
    if n == 0 {
        return Name::anonymous();
    }
    match ss.split_first() {
        None => Name::anonymous(),
        Some((s, rest)) => {
            if s.header().as_str().is_empty() {
                Name::anonymous()
            } else {
                Name::str(name_of_scopes_aux(rest, n - 1), s.header().clone())
            }
        }
    }
}

/// `findSuffixWithPrefix base seg`: the first suffix of `base` that begins with `seg`.
pub fn find_suffix_with_prefix(base: Name, seg: Name) -> LOption<Name> {
    find_suffix_match(&base, &seg, true).map_or_else(LOption::none, LOption::some)
}

/// `findSuffixWithPrefix.findSuffixMatch base seg allowOffset`.
pub fn find_suffix_with_prefix_find_suffix_match(
    base: Name,
    seg: Name,
    allow_offset: bool,
) -> LOption<Name> {
    find_suffix_match(&base, &seg, allow_offset).map_or_else(LOption::none, LOption::some)
}

fn find_suffix_match(base: &Name, seg: &Name, allow_offset: bool) -> Option<Name> {
    match (base.view(), seg.view()) {
        (_, NameView::Anonymous) => Some(Name::anonymous()),
        (NameView::Anonymous, _) => None,
        (NameView::Num { pre: p, i: n }, NameView::Num { pre: p2, i: n2 }) => {
            if n == n2 {
                if let Some(nm) = find_suffix_match(p, p2, false) {
                    return Some(Name::num(nm, n.clone()));
                }
            }
            if allow_offset {
                Some(Name::num(
                    find_suffix_match(p, seg, allow_offset)?,
                    n.clone(),
                ))
            } else {
                None
            }
        }
        (NameView::Str { pre: p, str: s }, NameView::Str { pre: p2, str: s2 }) => {
            if s.as_str() == s2.as_str() {
                if let Some(nm) = find_suffix_match(p, p2, false) {
                    return Some(Name::str(nm, s.clone()));
                }
            }
            if allow_offset {
                Some(Name::str(
                    find_suffix_match(p, seg, allow_offset)?,
                    s.clone(),
                ))
            } else {
                None
            }
        }
        (NameView::Str { pre: p, str: s }, _) => {
            if allow_offset {
                Some(Name::str(
                    find_suffix_match(p, seg, allow_offset)?,
                    s.clone(),
                ))
            } else {
                None
            }
        }
        (NameView::Num { pre: p, i: n }, _) => {
            if allow_offset {
                Some(Name::num(
                    find_suffix_match(p, seg, allow_offset)?,
                    n.clone(),
                ))
            } else {
                None
            }
        }
    }
}

/// `elabNamespace`: `namespace n`.
pub fn elab_namespace(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), NAMESPACE.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let n = arg(&stx, 1);
    add_namespace(m, lean_calls::init::prelude::get_id(&n))
}

/// `elabUniverse`: `universe u v ...`.
pub fn elab_universe(m: &mut CommandM<'_>, n: &Syntax) -> CommandResult<()> {
    for id in lean_calls::init::prelude::get_args(&arg(n, 1)).iter() {
        lean_calls::lean::elab::command::add_univ_level(m, id)?;
    }
    Ok(())
}

static COMMAND_END: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "end"]));

/// `elabEnd`: `end [Header[.]]`: the innermost scopes (as many as the header has components)
/// closed after the header is checked against their names.
pub fn elab_end(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
    let n = |i: u64| Nat::from_u64(i);
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), COMMAND_END.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let a1 = get_arg(&stx, &n(1));
    let (header_q, dangling_dot, end_size) = if lean_calls::init::meta::defs::is_none(&a1) {
        (None, false, n(1))
    } else {
        if !lean_calls::init::prelude::matches_null(a1.clone(), &n(2)) {
            return Err(crate::exception::unsupported_syntax_exception());
        }
        let ident = get_arg(&a1, &n(0));
        let t = get_arg(&a1, &n(1));
        let has_dot = if lean_calls::init::meta::defs::is_none(&t) {
            false
        } else {
            if !lean_calls::init::prelude::matches_null(t, &n(2)) {
                return Err(crate::exception::unsupported_syntax_exception());
            }
            true
        };
        let header = lean_calls::init::prelude::get_id(&ident);
        let size = lean_calls::lean::data::name::get_num_parts(&header);
        (Some(header), has_dot, size)
    };
    let scopes = crate::command::get_scopes(m)?;
    let num_scopes = scopes.iter().count();
    if num_scopes == 1 {
        lean_calls::lean::elab::builtin_command::throw_no_scope(m)?;
    }
    let headers = || {
        List::from_vec(
            scopes
                .iter()
                .map(|s| s.header().clone())
                .collect::<Vec<LString>>(),
        )
    };
    match header_q {
        None => {
            let info = CompletionInfo::end_section(stx.clone(), LOption::none(), false, headers());
            lean_calls::lean::elab::builtin_command::add_completion_info_at_elab_end(m, info)?;
            if let Some(name) = innermost_scope_name_q(scopes.clone()).get().cloned() {
                lean_calls::lean::elab::builtin_command::throw_missing_name(m, name)?;
                return Ok(());
            }
        }
        Some(header) => {
            if end_size >= Nat::from_u64(num_scopes as u64) {
                lean_calls::lean::elab::builtin_command::throw_too_many_scope_components(
                    m,
                    header,
                    scopes.clone(),
                )?;
                return Ok(());
            }
            let info = CompletionInfo::end_section(
                stx.clone(),
                LOption::some(header.clone()),
                dangling_dot,
                headers(),
            );
            lean_calls::lean::elab::builtin_command::add_completion_info_at_elab_end(m, info)?;
            let scopes_name = name_of_scopes(scopes.clone(), &end_size);
            if !lean_calls::init::prelude::name_beq(&scopes_name, &header) {
                if lean_calls::init::prelude::name_beq(&scopes_name, &Name::anonymous()) {
                    lean_calls::lean::elab::builtin_command::throw_unnecessary_scope_name(
                        m, header,
                    )?;
                } else {
                    lean_calls::lean::elab::builtin_command::throw_scope_name_mismatch(
                        m,
                        header,
                        scopes.clone(),
                        &end_size,
                    )?;
                }
                return Ok(());
            }
        }
    }
    let k = end_size.to_u64().unwrap_or(u64::MAX) as usize;
    let s = m.with_state(|s| s.clone());
    let rest: Vec<Scope> = s.scopes().iter().skip(k).cloned().collect();
    m.state().set(s.with_scopes(List::from_vec(rest)));
    pop_scopes(m, &end_size)
}

// ---------------------------------------------------------------------------------------------
// `open`, `set_option`, `unlock_limits` and the small commands.

static COMMAND_OPEN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "open"]));

/// `modifyScope f` for a Rust `f`.
fn modify_scope_r(m: &mut CommandM<'_>, f: impl FnOnce(Scope) -> Scope) {
    m.state().update(|s| {
        let scopes: Vec<Scope> = s.scopes().iter().cloned().collect();
        let mut it = scopes.into_iter();
        let head = it
            .next()
            .expect("modifyScope: the scope stack is never empty");
        let mut out = vec![f(head)];
        out.extend(it);
        s.with_scopes(List::from_vec(out))
    });
}

/// `withRef ref x` in `CommandElabM`.
fn with_ref_cmd<R>(m: &mut CommandM<'_>, r: &Syntax, f: impl FnOnce(&mut CommandM<'_>) -> R) -> R {
    use lean_types::lean::elab::command::ContextApi as _;
    let ctx = m.ctx().clone();
    let new_ref = lean_calls::init::prelude::replace_ref(r, ctx.r#ref());
    let ctx = ctx.with_ref(new_ref);
    m.with_ctx(&ctx, f)
}

/// `elabOpen`: `open decls`: the current scope's open declarations replaced by the elaborated
/// ones.
pub fn elab_open(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), COMMAND_OPEN.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let decl = get_arg(&stx, &Nat::from_u64(1));
    let open_decls = lean_calls::lean::elab::builtin_command::elab_open_decl_at_elab_open(m, decl)?;
    modify_scope_r(m, move |scope| scope.with_open_decls(open_decls));
    Ok(())
}

/// `elabSetOption`: `set_option name value`: the scope's options (and the recursion depth
/// limit) updated, after the deprecation check.
pub fn elab_set_option(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    use lean_types::ProdApi;
    let (a1, a3) = (
        get_arg(stx, &Nat::from_u64(1)),
        get_arg(stx, &Nat::from_u64(3)),
    );
    let r = lean_calls::lean::elab::builtin_command::elab_set_option_at_elab_set_option(
        m,
        a1.clone(),
        a3,
    )?;
    let (options, decl) = (r.fst().clone(), r.snd().clone());
    let id = lean_calls::init::prelude::erase_macro_scopes(&lean_calls::init::prelude::get_id(&a1));
    with_ref_cmd(m, &a1, move |m| {
        lean_calls::lean::elab::builtin_command::check_deprecated_option_at_elab_set_option(
            m, id, decl,
        )
    })?;
    let depth = lean_calls::lean::elab::builtin_command::option_get_at_elab_set_option(
        &options,
        lean_calls::lean::util::rec_depth::MAX_REC_DEPTH.get(),
    );
    m.state().update(|s| s.with_max_rec_depth(depth));
    modify_scope_r(m, move |scope| scope.with_opts(options));
    Ok(())
}

/// `elabUnlockLimits`: `unlock_limits`: the heartbeat, recursion depth and instance heartbeat
/// limits off.
pub fn elab_unlock_limits(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    let opts = crate::command::get_scope(m)?.opts().clone();
    let zero = || Nat::from_u64(0);
    let set = |o, opt: &lean_types::lean::data::options::Option<Nat>| {
        lean_calls::lean::elab::builtin_command::option_set_at_elab_unlock_limits(
            o,
            opt.clone(),
            zero(),
        )
    };
    let opts = set(opts, lean_calls::lean::core_m::MAX_HEARTBEATS.get());
    let opts = set(opts, lean_calls::lean::util::rec_depth::MAX_REC_DEPTH.get());
    let opts = set(
        opts,
        lean_calls::lean::meta::synth_instance::MAX_HEARTBEATS.get(),
    );
    modify_scope_r(m, move |scope| scope.with_opts(opts));
    m.state().update(|s| s.with_max_rec_depth(zero()));
    Ok(())
}

/// `hasNoErrorMessages`: no error in the message log.
pub fn has_no_error_messages(m: &mut CommandM<'_>) -> CommandResult<bool> {
    Ok(!m.with_state(|s| lean_calls::lean::message::has_errors(s.messages())))
}

/// `elabEndLocalScope`: the internal `end_local_scope n` (of `cmd in cmd`).
pub fn elab_end_local_scope(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let depth = lean_calls::init::meta::defs::to_nat(&get_arg(stx, &Nat::from_u64(1)));
    lean_calls::lean::elab::builtin_command::set_delimits_local_at_elab_end_local_scope(m, depth)?;
    Ok(())
}

/// `elabEoi`: end of input.
pub fn elab_eoi(_m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    Ok(())
}

/// `elabExit`: `exit`, a warning.
pub fn elab_exit(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    let msg = lean_calls::lean::message::string_to_message_data(LString::new(
        "using 'exit' to interrupt Lean",
    ));
    lean_calls::lean::elab::builtin_command::log_warning_at_check_deprecated_option(m, msg)?;
    Ok(())
}

/// `elabChoiceAux choiceStx i`: the first alternative from `i` on whose elaborator accepts it
/// (recorded as the choice node's resolution).
pub fn elab_choice_aux(m: &mut CommandM<'_>, choice_stx: Syntax, i: Nat) -> CommandResult<()> {
    use lean_types::lean::elab::info_tree::types::{
        ChoiceResolutionInfo, ChoiceResolutionInfoApi, Info, InfoApi,
    };
    use lean_types::lean::exception::ExceptionView;
    if !(i < lean_calls::init::prelude::get_num_args(&choice_stx)) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let r = (|| -> CommandResult<()> {
        lean_calls::lean::elab::command::elab_command(m, get_arg(&choice_stx, &i))?;
        let info = Info::of_choice_resolution_info(ChoiceResolutionInfo::mk(
            choice_stx.clone(),
            i.clone(),
        ));
        crate::info_tree::main::push_info_leaf(m, info);
        Ok(())
    })();
    match r {
        Ok(()) => Ok(()),
        Err(ex) => {
            let unsupported = !lean_calls::lean::exception::is_interrupt(&ex)
                && matches!(ex.view(), ExceptionView::Internal { id, .. }
                    if lean_obj::Value::as_obj(id).unbox() == lean_obj::Value::as_obj(lean_calls::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get()).unbox());
            if unsupported {
                elab_choice_aux(m, choice_stx, i.add(&Nat::from_u64(1)))
            } else {
                Err(ex)
            }
        }
    }
}

/// `elabChoice`: a command choice node: its alternatives tried in order.
pub fn elab_choice(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    elab_choice_aux(m, stx, Nat::from_u64(0))
}

/// `throwNoScope`: the error for `end` with no open scope.
pub fn throw_no_scope(m: &mut CommandM<'_>) -> CommandResult<()> {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let text = |s: &str| lean_calls::lean::message::string_to_message_data(LString::new(s));
    let msg = MessageData::compose(
        text("Invalid `end`: There is no current scope to end"),
        lean_calls::lean::message::note(text(
            "Scopes are introduced using `namespace` and `section`",
        )),
    );
    lean_calls::lean::elab::builtin_command::throw_error_at_elab_module_doc(m, msg)?;
    Ok(())
}

/// `containsId ids id`: whether the identifier `id` is among `ids` (a hole never is).
pub fn contains_id(ids: &lean_obj::LArray<TSyntax>, id: &TSyntax) -> bool {
    let raw = |t: &TSyntax| Syntax::from_obj(lean_obj::Value::as_obj(t).clone());
    let id = raw(id);
    lean_calls::init::prelude::is_ident(&id)
        && ids.iter().any(|i| {
            lean_containers::name::quick_cmp(
                &lean_calls::init::prelude::get_id(&raw(i)),
                &lean_calls::init::prelude::get_id(&id),
            ) == std::cmp::Ordering::Equal
        })
}

/// `elabInitQuot`: `init_quot`: the quotient primitives added to the environment.
pub fn elab_init_quot(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    use lean_types::lean::declaration::{Declaration, DeclarationApi};
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(
        0,
        |m, _args| {
            lean_calls::lean::add_decl::lean_add_decl(m, Declaration::quot_decl(), false)
                .map(|_| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::elab::command::lift_core_m::<Obj>(m, lean_obj::Value::into_obj(k))?;
    Ok(())
}

/// `elabInclude`: `include x y`: the named section variables always included from now on (and no
/// longer omitted).
pub fn elab_include(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    if !lean_calls::init::prelude::is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "include"]),
    ) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let ids = lean_calls::init::prelude::get_args(&get_arg(&stx, &Nat::from_u64(1)));
    let sc = get_scope(m)?;
    let mut vars: Vec<Name> = Vec::new();
    for d in sc.var_decls().iter() {
        let d = Syntax::from_obj(lean_obj::Value::as_obj(d).clone());
        vars.extend(
            crate::command::get_bracketed_binder_ids(m, d)?
                .iter()
                .cloned(),
        );
    }
    let eq =
        |a: &Name, b: &Name| lean_containers::name::quick_cmp(a, b) == std::cmp::Ordering::Equal;
    let mut uids: Vec<Name> = Vec::new();
    for id in ids.iter() {
        let n = lean_calls::init::prelude::get_id(id);
        match vars.iter().position(|v| eq(v, &n)) {
            Some(idx) => uids.push(
                sc.var_u_ids()
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| <Name as NameApi>::anonymous()),
            ),
            None => {
                let text =
                    |s: &str| lean_calls::lean::message::string_to_message_data(LString::new(s));
                let msg = [
                    text("invalid 'include', variable `"),
                    lean_calls::lean::message::of_syntax(id.clone()),
                    text("` has not been declared in the current scope"),
                ]
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty");
                lean_calls::lean::elab::builtin_command::throw_error_at_elab_module_doc(m, msg)?;
                return Ok(());
            }
        }
    }
    modify_scope_r(m, |sc| {
        let mut included: Vec<Name> = sc.included_vars().iter().cloned().collect();
        included.extend(uids.iter().cloned());
        let omitted: Vec<Name> = sc
            .omitted_vars()
            .iter()
            .filter(|o| !uids.iter().any(|u| eq(u, o)))
            .cloned()
            .collect();
        sc.with_included_vars(List::from_vec(included))
            .with_omitted_vars(List::from_vec(omitted))
    });
    Ok(())
}

/// `elabWithExporting`: `#with_exporting cmd`: `cmd` elaborated in the exporting context.
pub fn elab_with_exporting(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !lean_calls::init::prelude::is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "withExporting"]),
    ) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let cmd = get_arg(&stx, &Nat::from_u64(1));
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            lean_calls::lean::elab::command::elab_command(m, cmd.clone()).map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::elab::builtin_command::with_exporting_at_elab_with_exporting(
        m,
        lean_obj::Value::into_obj(k),
        true,
    )?;
    Ok(())
}

/// `elabExport`: `export ns (x y)`: aliases `currNamespace.x` for the resolved `ns.x`.
pub fn elab_export(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use crate::info_tree::main::InfoTreeM;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    if !lean_calls::init::prelude::is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "export"]),
    ) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let ns = get_arg(&stx, &Nat::from_u64(1));
    let ids = lean_calls::init::prelude::get_args(&get_arg(&stx, &Nat::from_u64(3)));
    let nss = lean_calls::lean::elab::builtin_command::resolve_namespace_at_elab_export(m, ns)?;
    let curr = get_scope(m)?.curr_namespace().clone();
    let self_export = {
        let v: Vec<&Name> = nss.iter().collect();
        v.len() == 1 && lean_containers::name::quick_cmp(v[0], &curr) == std::cmp::Ordering::Equal
    };
    if self_export {
        let msg = lean_calls::lean::message::string_to_message_data(LString::new(
            "invalid 'export', self export",
        ));
        lean_calls::lean::elab::builtin_command::throw_error_at_elab_module_doc(m, msg)?;
        return Ok(());
    }
    let mut aliases: Vec<(Name, Name)> = Vec::new();
    for id_stx in ids.iter() {
        let id = lean_calls::init::prelude::get_id(id_stx);
        let decl_name =
            lean_calls::lean::elab::builtin_command::resolve_name_using_namespaces_at_elab_export(
                m, &nss, id_stx,
            )?;
        if m.get_info_state().enabled() {
            lean_calls::lean::elab::builtin_command::add_const_info_at_elab_docs_to_verso(
                m,
                id_stx.clone(),
                decl_name.clone(),
                LOption::none(),
            )?;
        }
        aliases.push((
            lean_calls::init::prelude::name_append(curr.clone(), id),
            decl_name,
        ));
    }
    m.state().update(|s| {
        let mut env = s.env().clone();
        for (a, e) in aliases {
            env = lean_calls::lean::resolve_name::add_alias(env, a, e);
        }
        s.with_env(env)
    });
    Ok(())
}

/// `elabCheck`: `#check e` (stuck instance problems ignored).
pub fn elab_check(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    elab_check_core(m, true, stx)?;
    Ok(())
}

/// `elabSynth`: `#synth C`: the instance found for `C`, logged (the environment left unchanged).
pub fn elab_synth(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let term = get_arg(stx, &Nat::from_u64(1));
    let body = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            (|| -> CommandResult<()> {
                let inst = crate::term::term_elab_m::elab_term(
                    m,
                    term.clone(),
                    LOption::none(),
                    true,
                    true,
                )?;
                crate::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
                let inst =
                    lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, inst)?;
                let val = lean_calls::lean::meta::synth_instance::meta_synth_instance(
                    m.inner_mut(),
                    inst,
                    LOption::none(),
                )?;
                lean_calls::lean::elab::builtin_command::log_info_at_elab_synth(
                    m,
                    lean_calls::lean::message::of_expr(val),
                )?;
                Ok(())
            })()
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    let elab_fn = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, _args| {
            crate::term::term_elab_m::with_decl_name(
                m,
                name_of(&["_synth_cmd"]),
                lean_obj::Value::into_obj(body.clone()),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let run = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            lean_calls::lean::elab::command::run_term_elab_m::<Obj>(
                m,
                lean_obj::Value::into_obj(elab_fn.clone()),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let env = m.with_state(|s| s.env().clone());
    lean_calls::lean::elab::builtin_command::with_env_at_elab_check_core(
        m,
        lean_calls::lean::environment::unlock_async(env),
        lean_obj::Value::into_obj(run),
    )?;
    Ok(())
}

/// `elabCheckCore ignoreStuckTC`: `#check e`: a constant's signature, or the type of the elaborated
/// term (the environment left unchanged).
pub fn elab_check_core(
    m: &mut CommandM<'_>,
    ignore_stuck_tc: bool,
    stx: Syntax,
) -> CommandResult<()> {
    if !lean_calls::init::prelude::is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "check"]),
    ) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let tk = get_arg(&stx, &Nat::from_u64(0));
    let term = get_arg(&stx, &Nat::from_u64(1));
    let body = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            (|| -> CommandResult<()> {
                use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
                use lean_types::lean::message::{MessageData, MessageDataApi};
                if lean_calls::init::prelude::is_ident(&term) {
                    let r = (|| -> CommandResult<bool> {
                        let cs = crate::info_tree::main::realize_global_const_with_infos(
                            m.inner_mut().inner_mut(),
                            &term,
                            None,
                        )?;
                        if let Some(c) = cs.iter().next().cloned() {
                            let info = CompletionInfo::id(
                                term.clone(),
                                lean_calls::init::prelude::get_id(&term),
                                false,
                                lean_calls::lean::local_context::EMPTY.get().clone(),
                                LOption::none(),
                            );
                            crate::info_tree::main::add_completion_info(m, info);
                            lean_calls::lean::elab::builtin_command::log_info_at_elab_check_core(
                                m,
                                &tk,
                                lean_calls::lean::pretty_printer::signature(c),
                            )?;
                            return Ok(true);
                        }
                        Ok(false)
                    })();
                    match r {
                        Ok(true) => return Ok(()),
                        Ok(false) => {}
                        Err(ex)
                            if lean_calls::lean::exception::is_interrupt(&ex)
                                || lean_calls::lean::core_m::is_runtime(ex.clone()) =>
                        {
                            return Err(ex);
                        }
                        Err(_) => {}
                    }
                }
                let e = crate::term::term_elab_m::elab_term(
                    m,
                    term.clone(),
                    LOption::none(),
                    true,
                    true,
                )?;
                crate::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                    m,
                    ignore_stuck_tc,
                )?;
                let tk2 = tk.clone();
                let e2 = e.clone();
                crate::term::term_elab_m::with_ref(m, &tk2, move |m| {
                    lean_calls::lean::meta::check::meta_check(m.inner_mut(), e2, 0).map(|_| ())
                })?;
                let e = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, e)?;
                let never = lean_obj::closure::Closure::from_fn(1, |_args| Obj::boxed(0));
                let e = lean_calls::lean::elab::term::term_elab_m::level_m_var_to_param(
                    m,
                    e,
                    lean_obj::Value::into_obj(never),
                )?;
                if lean_calls::lean::util::sorry::is_synthetic_sorry(&e) {
                    return Ok(());
                }
                let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), e.clone())?;
                let msg = MessageData::compose(
                    MessageData::compose(
                        lean_calls::lean::message::of_expr(e),
                        lean_calls::lean::message::string_to_message_data(LString::new(" : ")),
                    ),
                    lean_calls::lean::message::of_expr(ty),
                );
                lean_calls::lean::elab::builtin_command::log_info_at_elab_check_core(m, &tk, msg)?;
                Ok(())
            })()
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    let elab_fn = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, _args| {
            crate::term::term_elab_m::with_decl_name(
                m,
                name_of(&["_check"]),
                lean_obj::Value::into_obj(body.clone()),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let run = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            lean_calls::lean::elab::command::run_term_elab_m::<Obj>(
                m,
                lean_obj::Value::into_obj(elab_fn.clone()),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let env = m.with_state(|s| s.env().clone());
    lean_calls::lean::elab::builtin_command::with_env_at_elab_check_core(
        m,
        lean_calls::lean::environment::unlock_async(env),
        lean_obj::Value::into_obj(run),
    )?;
    Ok(())
}
